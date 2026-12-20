# 整体架构、前端建模与 SMT 底座

这篇文档基于源码梳理 Asympta 的基础架构：C++ 源码如何被 Clang 前端转成带条件的线性整数关系（`asympta/frontend/`）、区域与契约如何组织（`asympta/core/ir.py`、`dependencies.py`），以及求解器封装如何高效地批量驱动 Z3（`asympta/core/smt.py`）。

---

## 一、端到端调度流水线（`asympta/engine.py`）

一次 `analyze(source, entry='solve', size='n', seconds=30.0)` 按以下四步执行：

```mermaid
flowchart TD
    A["1. Program(source)<br/>frontend/clang.py<br/>调用 clang++ 导出 AST 与字节位置"] --> B["2. Model(prog, entry, size)<br/>frontend/lower.py<br/>构造 Region 区域树与单步转移 Circuit"]
    B --> C["3. prepare(model, deadline)<br/>transitions/summary.py<br/>自底向上生成静态通用摘要 Contract.general"]
    C --> D["4. Engine.region(root, (n>=1), Scope('n'))<br/>engine.py<br/>沿区域树递归求解、内外双闭环收敛并逐点合成"]
    D --> E["按源码行号聚合 Result，附带 opaque_inputs 与 stats"]
```

核心数据结构分层如下：

- **`Circuit`（`core/ir.py`）**：全局唯一的符号表与 SMT-LIB 声明流（所有 C++ 变量名都映射成内部生成的 `s0, s1, ...`，不把 C++ 标识符直接送进 SMT，避免命名冲突）。
- **`Region`（`core/ir.py`）**：程序结构节点，分三类：`'entry'`（顶层顺序代码）、`'loop'`（含回边的循环）和 `'rec'`（递归函数头）。
- **`Contract`（`core/ir.py`）**：每个子区域对外暴露的契约，严格区分两类作用域：
  - `general`：对**任意实参/入口**都成立的静态通用摘要，由 `prepare()` 一次性算出；
  - `local`：只在**当前调用上下文**下成立的局部结论（前缀界、出口等式、跨层计数等）。
  - `Region.step_facts()` 只把**直接子区域**的 `general` 摘要装入父区域单步求解器，不把正在求的自身出口当成前提，避免循环自证。

---

## 二、前端建模：从 C++17 到符号状态转移

### 1. 保持在 `QF_LIA` 线性整数片段（`frontend/arithmetic.py`、`core/ir.py`）

`Circuit` 在初始化时将 SMT 逻辑锁定为 `(set-logic QF_LIA)`（无量词线性整数算术），以保证单次 Z3 查询足够快且可控：

- **常量乘除与取模**：若右侧（或乘法任一侧）为已知整数常量，直接展开为线性公式。特别地，SMT-LIB 的原生 `div` 是欧几里得除法，而 C++ 整数除法**向零截断**，因此 `arithmetic.py:linear()` 显式编码负数分支：

$$
\text{trunc}(a / k) = \begin{cases} \lfloor a / |k| \rfloor & a \ge 0 \\ -\lfloor (-a) / |k| \rfloor & a < 0 \end{cases} \quad (k > 0,\; k < 0 \text{ 时再取反})
$$

- **变量相乘与变量相除**：当两个操作数都是符号变量时，不引入非线性项，而是分配 fresh symbol，并记录到 `Circuit.products` / `Circuit.quotients` 供规模界和增长图事后做代数推界，同时写入安全的线性公理：
  - `Circuit.product(a, b)`：将因子展平排序（最多 12 个因子）以复用重复乘积符号，附加公理 `a > 0 ∧ b > 0 => x >= a ∧ x >= b`；
  - `Circuit.quotient(a, b)`：记录 `(a, factors(b))`，附加公理 `a >= 0 ∧ b > 0 => 0 <= q <= a`；
  - 取模 `%`：附加公理 `a >= 0 ∧ b > 0 => 0 <= v < b`。
- **常量延迟传播（`resolve_constants()`）**：只有在整个循环里未被修改的变量（`r.pre[k] == r.post[k]`）才能继承入口常量，并在看完全部写入（含嵌套子循环副作用）之后再把原本延迟的乘除算术补成线性等式 `(= v expr)`。递归形参即便在当前帧未修改，也可能在下一帧变化，因此绝不继承入口常量。

### 2. 存储、容器与保守别名模型（`frontend/storage.py`、`calls.py`）

`Store` 把「存储身份」与「表达式求值」分开处理：

- **追踪哪些对象**：基础整型/布尔类型（`is_integer_type`）、序列容器的长度（`std::vector`、`deque`、`string`/`basic_string`、`list`、`stack`、`queue`），以及无基类、无指针遍历的简单结构体（按声明顺序展平为 `obj.field` 键）。
- **容器长度语义（`calls.py:member()`）**：对被追踪容器直接建模其长度变化：`push_back`/`emplace_back`/`push` 令长度 `+1`，`pop_back`/`pop_front`/`pop` 令长度 `-1`，`clear` 置 `0`，`resize`/`assign(n, v)` 置新长度，`swap` 互换长度；只读或容量查询（`back`、`top`、`begin`、`reserve` 等）保持长度不变；未建模的修改方法则保守 `forget` 该容器长度。
- **数组元素与未知效应**：`a[i]`、`v[i]` 等元素读取返回 `opaque('element')`（一个独立 fresh symbol）；但每次访问通过 `Flow.opaque()` 把来源和源码字节偏移记进 `model.sources`，若最终某执行点推出 `unknown`，`dependencies.py:sources()` 会沿控制流切片反查并输出 `opaque_inputs` 诊断。
- **保守别名与逃逸（`exposed()`、`forget()`）**：预处理阶段扫描所有取地址 `&x` 操作写入 `model.addresses`；无法解析到具体左值的引用写入 `model.escaped`。发生间接写入、外部非 `const` 调用或递归写引用参数时，保守清空所有可能受影响单元（用 `ite(act, opaque, old)` 覆盖）。

### 3. 循环 `Region` 的五套状态与三种出口条件（`frontend/lower.py`）

遇到 `for` / `while` / `do-while` / 范围 `for` 时，`Flow.loop()` 会创建一个 `Region('loop')`，精准区分以下符号集合：

| 字段 | 含义 | 为什么必须区分 |
|---|---|---|
| `initial` | 进入循环前的变量环境快照 | 用于建立循环头相对入口的归纳界与首尾相消起点 |
| `pre` | 某次循环头测试前的 fresh 符号 | 通用单步转移的输入状态 $X$ |
| `post` | 跑完一轮循环体和步进后的符号 | 单步转移的输出状态 $X'$（被 `back` 条件保护） |
| `failed` | 前测条件自身改写过的变量（如 `while (i++ < n)`） | 即使循环体一次未执行，失败的前测仍会修改外层状态；此时自动禁用依赖「零次无副作用」的优化 |
| `outputs` | 整个循环退出后写回外层的 fresh 符号 | 所有可能被修改的外部变量均在此分配新符号 |

同时区分三个布尔条件：
- **`guard`**：本轮循环条件成立；
- **`back`**：本轮未触发 `break` 也未 `return`（`do-while` 还要再合取后测条件）；
- **`next_body`**：`back ∧ replay(guard, post)`——表示**本轮结束后下一轮确实还会进入循环体**。增长图和势能支付只在 `next_body` 下检查进度，允许最后一次循环体提前越界或退出；
- **`final_fact`**：仅对非 `do-while`、非范围 `for`、带显式条件 `cond`、`back == TRUE`、前测无写入（`not r.test_writes`）且循环体不含 `BreakStmt`/`ReturnStmt`/`CXXTryStmt` 的循环，用 `outputs` 重放得到 `¬guard(outputs)`，仅在证明循环有限终止（`contract.finite`）后才暴露给后续语句。

另外，循环前测条件的执行点标记 `final_test=True`，拆分成「随循环体执行的次数」与「最终失败的那 1 次检查」两项独立贡献，在顶层再相加，确保零次循环时条件检查仍准确计为 $O(1)$。

### 4. 函数内联与递归边（`frontend/calls.py`）

- 初始化时用 DFS 找调用图中的回边，把被回边指向的函数记为 `rec_headers`。
- **非递归调用**：直接按调用上下文内联展开（防止路径爆炸：最大调用栈深 24、总展开次数上限 128）。
- **递归调用**：首次进入 `rec_headers` 函数时创建 `Region('rec')`，其后在函数体内（或内部循环中）再次遇到同一函数时，由 `calls.py:edge()` 登记一条 `Edge(enabled, args, result, loops)`（记录调用条件、实参、返回值符号以及包裹它的循环列表），并保守 `forget` 非 `const` 引用实参与逃逸状态。若递归调用发生在循环头测试中或跨函数交错成不可解环，直接标记 `invalid`。

---

## 三、控制流依赖切片（`asympta/core/dependencies.py`）

为了避免把与复杂度无关的临时变量送进坐标模板和仿射空间，`control_symbols()` 构造一张跨区域边界的依赖图 `Circuit.links`：

- 起点 `roots` 收集所有区域的 `enter`、`guard`、`back`、`range_length`、递归调用条件与实参，以及全部执行点的 `enabled` 条件；
- 每个循环的 `pre[k]` 链接到 `initial[k]`、`post[k]` 和递归调用实参；`outputs[k]` 链接到 `pre[k]` 与 `failed[k]`；返回值链接到 `return_expr`；
- 沿 `Circuit.dependencies_of(roots)` 做反向可达切片，得到 `c.control`。

这是一个**纯搜索裁剪**：即使某变量不在切片里，Z3 依然能看到完整的转移公式，裁剪只会减少无关候选，不会破坏正确性。

---

## 四、SMT 求解器封装：批量反例剪枝与 Houdini 归纳（`asympta/core/smt.py`）

Asympta 不依赖 `z3-solver` Python 包，而是通过 `ctypes` 直接加载系统动态库 `libz3`，调用 `Z3_eval_smtlib2_string`。

1. **单调增强的 `RegionSolver`**：
   - 每个区域激活维护一个独立 Z3 上下文（单次查询超时 3000 ms，并检查全局 `deadline`）；
   - 通过 `sync()` 增量加载 `Circuit.smt` 中新增的声明行；
   - 临时查询通过 `query()` 包裹在 `(push) ... (pop)` 中，不污染主上下文；在一次激活内主上下文的断言只增不减，因此按 `proved[tuple(assumptions)]` 缓存已证结论完全安全。
2. **批量反例淘汰 `keep(solver, assumptions, candidates)`**：
   - 面对几十上百条候选性质（如单调坐标、增长边、规模天花板），不是逐条问 Z3，而是定义布尔变量 `b0, b1, ...` 并一次性检查：

$$
\text{assumptions} \;\land\; \neg(b_0 \land b_1 \land \dots \land b_{m-1})
$$

   - 若返回 **UNSAT**：全部剩余候选一次性得证并写入缓存；
   - 若返回 **SAT**：通过 `(get-value (b0 b1 ...))` 在同一个反例模型里一次性找出所有取 `false` 的候选全部删掉，再对剩余候选重复查询。实践中几轮就能收敛，大幅降低 Z3 调用次数。
3. **同步归纳 `inductive(z, context, start, current, successors)`**：
   - 经典的 **Houdini 迭代**：先用 `keep` 筛出在入口 `start` 成立的候选集合 $S$；
   - 再把 $S$ 中所有候选在当前态 `current` 的版本**同时作为归纳假设**，验证每个 `successor` 在各自守卫条件下是否保持 $S$；
   - 删去被反例推翻的候选，循环直至整个集合同时保持（不动点）。这允许互相依赖的不变量（例如 `i >= 0` 与 `s >= 0`）一起被证出来。

---

## 五、三大领域与八项核心能力索引

在以上前端、区域树与 Z3 底座之上，所有数学推理组织为三大领域、八项核心能力：

1. **规模界分析（`asympta/bounds/`）**：表达式规模推导与传播 → [recursion-and-bounds.md](recursion-and-bounds.md)
2. **不变量与关系分析（`asympta/invariants/`）**：归纳不等式、仿射等式 → [affine-invariants.md](affine-invariants.md)
3. **执行次数与累计费用分析（`asympta/transitions/`）**：
   - 增长图、级数求和（及实验性重置分段）→ [growth-graph.md](growth-graph.md)
   - 几何收缩、递归树求和 → [recursion-and-bounds.md](recursion-and-bounds.md)
   - 势能摊还 → [potential-amortization.md](potential-amortization.md)
   - 内外两层闭环调度 → [iteration-and-feedback.md](iteration-and-feedback.md)
