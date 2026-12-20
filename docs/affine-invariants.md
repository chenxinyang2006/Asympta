# 仿射关系发现、前缀累加与循环头不变量

核心源码：`asympta/invariants/affine.py`、`asympta/invariants/header.py`、`asympta/transitions/loops.py`。

这一领域解决两件事：
1. 在所有合法执行路径上自动找出变量之间的**精确线性等式**（以及需要追踪的新线性组合坐标）；
2. 用 Houdini 同步归纳在循环头验证一批**不等式不变量**，为增长图、几何收缩与势能支付提供前提。

---

## 一、精确有理数仿射包算法（`invariants/affine.py`）

`hull(z, context, vector, *, children=(), seeds=())` 是一个通用内核，同时服务于三类场景：
- **单步仿射包**（`children=()`）：找循环单步回边上恒成立的线性等式（`loops.py:LoopRelation.step`）；
- **循环头归纳仿射等式**（`children=[('true', pre)]`）：找从循环入口出发、沿所有回边归纳保持的等式（`affine.py:infer`）；
- **递归树归纳仿射等式**（多条子调用 `children`）：找递归函数返回值及子树事件计数的精确闭式（`frames.py:induct`）。

### 算法步骤（CEGIS + 有理数 RREF）

把待观察的 $m$ 维表达式向量 `vector` 加上常数项 `1`，扩成 $m + 1$ 维齐次行向量 `[1, v_1, ..., v_m]`。算法维护已采样的线性无关样本矩阵 `rows`：

1. **精确零空间求解（`normals(rows, m + 1)`）**：
   - 使用 Python `fractions.Fraction` 对 `rows` 做精确有理数行最简形消元（RREF），避免任何浮点舍入误差；
   - 对每个自由列构造基向量，再用所有分母的最小公倍数 `lcm` 缩放成整数法向量 `orth`；
   - 每条法向量 $(c_0, c_1, \dots, c_m)$ 对应候选线性等式 $c_0 \cdot 1 + \sum_{j=1}^{m} c_j v_j = 0$。若 `orth` 为空（矩阵已满秩），说明不存在非平凡线性等式，立即返回 `[]`。
2. **反例采样（`countermodel`）**：
   - 先优先检查尚未被当前张成空间覆盖的 `seeds`（例如 `infer()` 传入入口态与一步像，先快速搭出初始基，避免一开始就让 Z3 解大系数线性丢番图方程）；
   - 再构造诱导假设（对每条 `child` 加上 `(=> guard (and ...orth(child)...))`），向 Z3 询问是否存在合法转移**违反**至少一条候选等式：
     - **UNSAT**：没有反例，当前 `orth` 即为在当前列空间中满足归纳闭合的仿射等式组（若 `rows` 为空说明前提本身不可满足，返回 `[]`）；
     - **SAT**：用 `(get-value (hull0 ...))` 读出反例点 `[1, val_0, ...]` 追加到 `rows`（每次至少让矩阵秩加 1，因此最多迭代 $m + 1$ 轮必终止）；
     - **UNKNOWN**：统计 `circuit.affine_unknown += 1` 并放弃本组等式，不引入未证明假设，不影响其他独立进度证明。

---

## 二、循环头坐标库与 Houdini 不等式归纳（`invariants/header.py`）

### 1. 坐标生成与控制流过滤（`Coordinates`）

- **`choose_refs(c, r)`**：把 `SIZE`（即 `n`）排在首位，随后放入在循环内被修改且处于控制流切片 `c.control` 中的变量 `varied`，再放入循环内不变、受控制流依赖且不等于 `n` 的变量 `stable`。
- **`terms(dim, scale=2)`**：生成固定小系数模板：
  - 单变量：$\pm x_i$；
  - 两变量八边形：$\pm x_i \pm x_j$；
  - 两变量小系数缩放差：$\pm 2 x_i \mp x_j$ 与 $\pm x_i \mp 2 x_j$。
- **局部聚焦切片（`self.focus`）**：只保留能够到达本循环控制条件、事件、控制流算术或任意子孙循环控制条件的变量；只有全部变量都落在 `active` 集合内的模板才会进入 `self.progress`（增长图与势能的候选池），而循环头不变量仍保留完整词汇表 `self.forms`。

### 2. 仿射新坐标注入（`Coordinates.extend` + `Closure.install`）

一旦单步仿射包发现某条等式行，提取其位移列系数和状态列系数，经 `normalized()`（除以最大公约数 `gcd` 并令首个非零系数为正）标准化成稀疏坐标 $g$（例如 `x - 7*y`、`i + j + k`、`4*i - st`）：

- `Coordinates.extend(g, names)` 把 $g$ 以入口值为中心，生成正反两个新坐标：

$$
g(X) - g(X_{\text{init}}), \qquad g(X_{\text{init}}) - g(X)
$$

  （入口处值恒为 `0`），直接追加进 `self.progress` 供增长图和势能支付使用；
- `Closure.install()` 立刻用 `inductive()` 检验这些新坐标在回边上是否保持非负（`>= 0`），通过者直接强化到循环头。

### 3. 循环头不变量推导（`header()`）

1. 若循环里至少有 2 个控制流变量变化，先调 `affine.infer()` 尝试发现循环头归纳仿射等式 `eq`；
2. 收集常量集合 `constants`：基础 `{0, 1, -1}` 加上循环内出现过的字面量 `v` 及其 `-v, 1-v, v-1`（范围 `1 < |v| <= 1024`）；
3. 生成候选不等式：
   - 对单变量坐标生成 `f >= k`（遍历 `constants`）以及符号入口比较 `f >= init[f]`；
   - 对两变量坐标生成 `f >= 1, 0, -1`；
4. 用 `inductive()` 在 `base ∪ eq` 下做一次 Houdini 同步归纳（验证所有 `guard ∧ back` 回边同时保持），对同一坐标只保留最强的常量下界，同时保留符号入口比较。

---

## 三、单步到前缀：`LoopRelation` 的列选择与出口语义（`transitions/loops.py`）

### 1. 自动挑选四类列（`LoopRelation.step`）

对每个循环，`LoopRelation` 构造如下向量送进 `hull(z, (*context, r.back), vector)`：

1. **位移列（`changed`）**：所有被改动变量的单步变化 $X'_k - X_k$；
2. **事件指示列（`events`）**：所有非最终测试执行点、子循环进入条件及被外层请求的计数守卫，编码为 `(ite e 1 0)`；
3. **源状态列（`keys`）**：属于 `changed` 且在控制流切片中的变量当前值 $X_k$；
4. **分段观察列（`extra`）**：由 `observations()` 自动提取——遍历影响 `guard`、`back`、`events` 的纯函数表达式（只依赖循环头变量、不含外部不透明读），将其自身及其中比较式的正部截断（如 $(b - a)^+$、$(b - a + 1)^+$）求单步差分 `post(q) - q` 加入列向量。这样即使条件里出现等值跨越（如 `if (i == c) cnt++;`），正部截断的差分也能在仿射空间里首尾相消，精确限制命中次数。

### 2. 累加 $K$ 轮得到前缀不变量（`prefix()`）

设单步回边满足 $a + A\Delta X + B E + C X + D\Delta Q = 0$，引入非负整数步数 $K$、各事件累计命中数 $H_e$（满足 $0 \le H_e \le K$）和状态前缀和 $S_k$，沿 $K$ 条回边逐轮相加即得：

$$
aK + A(X - X_0) + B H + C S + D\bigl(Q(X) - Q(X_0)\bigr) = 0.
$$

同时编码 $K = 0$（所有变化量回到 `initial`、`S = 0`）与 $K > 0$（入口 `guard` 成立，且当 `last=True` 用于出口摘要时，存在前一轮状态 `prev` 满足单调方向、`guard`、`back` 并一步转移到当前态 `state`）的精确析取。

### 3. 静态准备与完整出口（`prepare()` 与 `complete()`）

- **`prepare(z)`**（在全局 `summary.py:prepare()` 中调用）：
  1. 先找各变化变量的单调方向 `directions`（`>=` / `<=`）；
  2. 用 `observations()` 提取的排名候选 `ranks`（含其相反数）检查是否存在全局严格下降非负秩函数（`g >= 0 ∧ post(g) < g`）；只有证出终止才继续建出口摘要（防止无限循环导出假出口）；
  3. 调 `step()` 求单步仿射包，再调 `complete()` 生成完整出口契约写入 `r.contract.general`。
- **`complete()`**：把循环结束拆成两种互斥情形：
  - **`done`（正常前测失败退出）**：`¬guard(state)`，输出为 `failed`（若前测有写入）或 `state`；
  - **`abrupt`（异常退出，如 `break` / `return` / `do-while` 后测失败）**：`exiting = guard(state) ∧ ¬back(state)`，输出为 `post(state)`；
  - 同时将事件总计数定义为 `counts[e] = H_e + ite(exiting ∧ e(state), 1, 0)`，总迭代次数为 `K + ite(exiting, 1, 0)`，完整覆盖最后一步。

---

## 四、已知边界

- **只识别线性关系**：对于二次或更高次抵消（如 `x += 2*w*y + w*w + i; y += w;` 里的 `x - y*y`），该非线性组合本身不存在对应的线性法向量，因此无法通过线性消元消去 `w`（但循环中其他仍满足线性关系的变量等式依然可以正常发现）；
- **求解超时保守放弃**：若某次 `countermodel` 返回 `unknown`，会递增 `affine_unknown` 并直接清空该组候选等式，宁松勿错；
- **纯表达式过滤**：`observations()` 会跳过依赖外部不透明读（如数组元素 `a[i]`）的表达式，因为只有循环头状态的纯函数才能在相邻轮次之间首尾相消。
