# 规模界代数、几何收缩与递归树分析

核心源码：`asympta/bounds/orders.py`、`asympta/bounds/size.py`、`asympta/transitions/growth.py`（`contraction`）、`asympta/transitions/frames.py`、`asympta/transitions/recurrence.py`、`asympta/engine.py`（`recursive`、`chain`）。

---

## 一、渐近阶代数与多尺度作用域（`asympta/bounds/orders.py`）

### 1. 三类 `Order` 表示

- **基础阶对 `(a, b)`**：$a, b$ 为精确有理数（`Fraction`）或整数，代表 $O\bigl(m^a (\log m)^b\bigr)$（其中 $m$ 是当前作用域的局部规模）；约定 `ZERO = (-1, 0)`、`ONE = (0, 0)`、`LOG = (0, 1)`、`N = (1, 0)`、`UNKNOWN = None`。
- **混合多尺度多项式 `Series`**：在递归函数内部，工作量往往同时包含「随递归下降收缩的局部因子 $m$」和「固定不变的外层系数 $c(n)$」（例如 $m \cdot n + \log m \cdot n^2$）。`Series` 将其表示为有序二元组列表 `((local_pair, outer_order), ...)`（按局部次数从高到低排列）。
- **全尺度支配偏序 `within(a, b)` 与化简 `polynomial()`**：在 `Series` 合并项时，只有当某项的局部因子**和**外层系数同时被另一项支配时才会被消去——绝不能把外层规模 $n$ 与局部规模 $m$ 混为一谈。

### 2. 作用域栈 `Scope` 与安全择优 `key()`

- 顶层入口使用 `Scope('n')`；进入递归树时压入子作用域 `Scope(m_expr, outer=unit, size=root_order)`。
- `Scope.project(work)` 沿外层链调用 `substitute(work, size)`，把局部因子 $m$ 替换成其在根作用域的规模阶（局部尺度至少为 `ONE`，避免初值非正时误消为 `ZERO`）。
- **`Scope.key(work)`**：比较**同一目标的两份替代证明**时，先比较根尺度峰值 `project(work)`，再比较叶常数尺度（$m = 1$）下的工作量。注意：`key()` 只用于从多个有效上界中挑更紧者；两项独立贡献的求和永远必须用 `total()`，避免把不可比的混合项错丢。

---

## 二、规模界推导引擎 `Sizes`（`asympta/bounds/size.py`）

`Sizes` 在单个区域和单个 Z3 上下文中负责把非线性算术、乘积、商与见证符号转成线性查询，从而在不离开 `QF_LIA` 的前提下推导出变量的渐近上界。

### 1. 符号见证（`Circuit.magnitude` / `Sizes.witness`）

把已证的渐近阶 $O(B)$ 写回 Z3 给其他模块使用时，绝不能写 `x <= n`（因为 $O(n)$ 可能带常数系数 $100n$）。`Sizes.witness(order)` 为 `(scope, order)` 分配一个独立的正整数见证符号 `s_k`（仅附加公理 `s_k >= 1`），把「阶」安全地带入线性算术。

### 2. 基底构建与非线性反向迭代（`Sizes.basis`）

`basis(assumptions)` 从已知尺度出发，通过有限轮迭代把非线性算术的结果反向注入线性基底：

1. **初始基底**：放入 `'1': ONE`，并沿 `Scope` 栈向上收集每个作用域的主规模 `term: N` 及该作用域下可见的见证符号 `magnitudes`（外层项经 `lift()` 提升为局部无关的系数）。
2. **天花板生成（`ceilings()`）**：按阶从小到大把基底项分组，构造线性查询上界：

$$
\text{cap} = C \cdot \sum_{\text{order} \le L} t_i \qquad (C = \text{circuit.coefficient},\; \text{默认 } 1024).
$$

   对于混合 `Series`，若累计总界不被当前阶全尺度支配，会先尝试只用被当前阶支配的子集，再尝试全部累加项。
3. **批量线性查询（`linear()`）**：对每个目标表达式 $v$，从小天花板到大天花板依次用 `keep()` 检查 `(- cap) <= v <= cap`。由于区域内前提只增不减，无附加假设时证明的界会永久缓存进 `self.proven`，避免重复查询。
4. **非线性关系反向推界（最多迭代 `len(self.roots)` 轮）**：
   - **乘积正向推导**：若 $v = \prod x_i$ 且每个因子的规模已知，把 $|v|$ 以乘积阶加入基底；
   - **整数商正向推导**：先由 `divisors()` 检查分母是否满足 $1024 \cdot |d| \ge \text{anchor}$（证明分母至少是规模的某次幂 $m^k$，注意：只能用下界证消去，不能用上界），再将 $|q|$ 以 `quotient(size(num), k)` 加入基底；
   - **反向开根（`add_root`）**：无论是 exact product 还是串接的截断商 $|q| \cdot |b| \le |a|$（`relations()`），总有：

$$
\bigl(\min_i \max(0, x_i)\bigr)^d \le \max(0, \text{upper}).
$$

     `add_root()` 预先用线性 `ite` 构造出最小值表达式 `low = positive_part(min(x_i))`；一旦某轮算出 `positive_part(upper)` 的阶为 $U$，即将 `low` 以 `root(U, d)` 加入基底，从而在 `QF_LIA` 线性片段内实现反向开 $d$ 次根。

### 3. 幅度分桶累计（`Sizes.accumulate`）

当某变化量 $\Delta$ 的单步最大阶为 `order`，但大部分步骤幅度很小、只有极少数步骤达到 `order`（例如大多时候 `+1`，只有 $O(\log n)$ 次 `+n`）时，直接乘 `order * count` 会非常松。

`Sizes.accumulate(delta, order, changes, visits, split)` 遍历 `ceilings()` 中严于 `order` 的所有阶 `level`，**从最贵的桶倒序累加**：
- 对每个分界 `cap`，调 `visits(|delta| > cap)` 求超过该幅度的稀有命中次数 `hits`，将 `order * hits` 计入总和，再把当前剩余步的幅度降级为 `level`；
- 一旦部分和已经不优于朴素乘积 `coarse`，立即提前剪枝返回 `coarse`。

---

## 三、几何收缩（`transitions/growth.py:Growth.contraction`）

当循环控制流表现为「正距离按固定比例缩小」（如二分查找 `l = mid + 1`、`m /= 2`、或带下界条件的 `while (d >= 3) d -= d / 3;`——注意若条件仅写 `d > 0`，整数向零截断在 `d = 1` 或 `2` 时会死循环）时，用**负化坐标** $F = -d$（因此在 `hit` 下满足 $F < 0$，且随着 $d$ 变小，$F$ 递增满足 $\Delta F \ge 1$）：

1. 筛选 `strict` 中有绝对值上界 `caps[f]` 且在 `hit` 下满足 `x[f] < 0` 的坐标；
2. 构造收缩分母候选集合 `factors = {2, 3, 64} ∪ (r.literals ∩ [2, 64])`；
3. 在 `active = (event, next_body)` 下批量检验线性收缩不等式：

$$
d \cdot F_{\text{post}} \ge (d - 1) \cdot F_{\text{pre}} \quad \Longleftrightarrow \quad (-F_{\text{post}}) \le \frac{d - 1}{d} (-F_{\text{pre}}).
$$

4. 只要任一 $d$ 通过验证，直接给出对数界 `logarithm(caps[f])`。

---

## 四、递归分析完整管线（`engine.py:recursive`、`frames.py`、`recurrence.py`）

一次递归区域的分析依次经过四个阶段：

### 1. 静态调用摘要与分段仿射归纳（`frames.py:summarize_call`）

在 `prepare()` 阶段，对无循环包裹子调用的递归函数执行归纳摘要：

- **分段仿射特征映射（`feature_map`）**：除形参本身外，扫描所有影响执行点条件的比较式，构造正部特征 $(a - b)^+$（以及 $(a - 0)^+$），只需保留单侧方向因为 $(a - b)^+ - (b - a)^+ = a - b$；
- **联合仿射归纳（`induct`）**：为每条子调用边和每个直接事件守卫引入未知子树计数 `cost_ij`，把「本帧特征 + 返回值 + 累计计数（本帧 0/1 加上各启用子调用的 `cost_ij`）」一起送入 `affine.hull(..., children=children)`。
  - 空初始 span 首先逼迫 Z3 只看叶帧（无启用子调用），随后每次反例把归纳基向上扩展直到跨帧闭合；
  - 用 `projection()` 尝试解出单输出显式表达（仅当某条法向量对该目标输出列系数为 $\pm 1$ 且其余输出列系数均为 `0` 时才导出，不保证对每条事件都能解出，且不对输入形参施加额外限制），将解出的事件子树计数公式写入 `r.contract.counts`（例如证明 `f(k)` 的子树调用数或返回值等式 `f(k) == k`）。
- **返回值摘要（`returns`）**：
  - 若解出精确返回值公式（`exact=True`），直接写入 `r.facts` 与 `r.contract.general`（对任意输入总有定义）；
  - 若无精确等式，退而做 Houdini 同步归纳求返回值不等式（如 `0 <= ret <= m`），**故意只存入 `r.contract.returns` 而不加入下降证明的前提**——源码解释：不精确的契约可能存在空纤（无解输入），若提前注入可能伪造出假的终止证明；必须在先证出有限调用树后才启用。

### 2. 调用树求解与主定理（`recurrence.py:solve_tree`）

1. **参数归纳与严格下降度量**：在全部形参及两两差值 `i - j` 上做 Houdini 同步归纳（检查下界 `1, 0, -1024` 与上界 `start, 1024 * unit`），找入口规模 `roots` 并筛出沿所有调用边都严格下降（`child < parent`）的候选度量 `downs`。
2. **联合分支重数（`branching`）**：
   - 若递归调用包裹在循环内，优先读取该循环的仿射计数摘要（验证 $\le 64$），否则调用 `repetitions()` 对循环位移做二分搜索求常数迭代上限（上限 64）；
   - 把所有调用边的启用次数相加，用二分搜索 + Z3 求出联合分支上限 `arity`（保留互斥 `if/else` 分支的精确和，例如两个互斥递归调用算 `arity = 1` 而非 `2`）及叶条件 `leaf = (children == 0)`。
3. **四类调用树判定（按优先级）**：
   - **整数除数收缩（`divisors`）**：验证所有子调用满足 $b \cdot \text{child} \le \text{parent} + b$（允许常数舍入误差，因为已提前证出严格下降，舍入只增加常数层深），同时检查总质量是否几何衰减 `loses_mass`（`64 * sum(child^+) <= 63 * parent + 1024`）；
   - **总质量直接几何衰减**：即使没有固定整数除数，只要 `loses_mass` 成立，线性及更重工作量仍求和到根尺度；
   - **单分支比例收缩（`contracts`）**：验证 `64 * child <= 63 * parent + 64`（如单分支按比例缩减得对数深度）；
   - **分区势能（`partition`）**：针对多分支无固定除数但总规模守恒的递归（如 `f(k) + f(m - k)`），检验是否存在非负信用函数（`2*max(1, m) - 1` 或 `1 + m^+`）满足 $1 + \sum \text{credit}(\text{child}_i) \le \text{credit}(m)$，从而把总节点数压成 $O(m)$。
4. **主定理指数的安全有理近似（`exponent(arity, divisor)`）**：
   - 当 $\log_b a$ 为精确有理数 $p/q$ 时直接返回精确 `Fraction(p, q)`；
   - 当其为无理数（如 $\log_2 3$）时，在分母 `q = 256` 的网格上**向上取有理近似**（`divisor^high >= arity^256`），既防止高阶开根产生天文分母，又严格保证上界安全（且无理数情形下 `work[0] == e` 不会触发多余的 $\log$ 因子）。

### 3. 单链递归转循环视图（`chain_view` + `Engine.chain`）

若递归函数没有被循环包裹的子调用（`not any(e.loops for e in r.edges)`——即便 `branching()` 证明了 `arity == 1`，循环内的递归调用仍不走此路径），且每帧至多触发一次子调用（`tree.arity == 1`，或 `solve_tree` 未能证出下降但 Z3 证出所有调用边两两互斥），`chain_view()` 会把递归帧包装成一个等价的 `Region`：
- `back = next_body = OR(edge.enabled)`；
- `post[k]` 按嵌套 `ite` 拼出各子调用实参；
- 交给 `Engine.chain()` 跑完整的 `Progress` + `Closure` 循环分析，从而复用到增长图、仿射前缀、几何收缩和局部闭环。

### 4. 调用树/有限性后精化与返回值规模归纳（`tighten_visits`、`return_size`）

- 当 `solve_tree()` 已建立 `tree`（包括已证严格下降和有限分支重数、但总帧数尚待归纳计数补足的 `identity=True` 情形），或单链视图已给出有限帧数界（`visits[TRUE][0] is not None`）时，调用 `tighten_visits()` 消费 `frames.py` 提前算好的 `r.contract.counts` 进一步收紧各执行点访问次数（避免无限递归借用有限树恒等式）；
- 最后，对返回结果在控制流中的递归函数调用 `size.py:return_size()`：定义「超出所有启用子调用返回值绝对值之和的正盈余」：

$$
\text{excess} = \max\!\left(0,\; |\text{ret}| - \sum_{e} \text{ite}(e.\text{enabled},\; |e.\text{result}|,\; 0)\right).
$$

  因为子调用返回值沿调用树首尾相消，只需在当前帧用 `Sizes` 界定 `excess`（单链递归还可把叶帧和内部帧分开界定，避免叶帧的大常量被乘以树高），再沿 `Tree.subtree()` 累加并与直接上界 `|ret|` 取更紧者，最终转换到调用方尺度 `to_caller()` 写入 `r.contract.local` 供外层循环使用。
