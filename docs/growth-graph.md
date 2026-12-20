# 增长图、参数化级数求和与重置分段

核心源码：`asympta/transitions/growth.py`、`asympta/transitions/series.py`、`asympta/transitions/resets.py`、`asympta/transitions/progress.py`。

增长图针对**单个区域内、单个目标事件 `event` 的一次激活**，推导其命中次数上界，同时向上层导出可用于跨层求和的参数化工作量表示 `PowerBound`。

---

## 一、基础增长图构造与反推（`growth.py:Growth.prove`）

### 1. 候选坐标与全程单调性筛选

在进入增长图之前，`Progress.directions()` 已在 `self.r.next_body`（所有会继续下一轮的路径，**包含跳过目标事件的路径**）下通过批量 `keep()` 筛出两批坐标：
- `self.monotone`：满足 $\Delta F \ge 0$ 的坐标；
- `self.possible`：从 `monotone` 中剔除恒满足 $\Delta F = 0$（静止不动）的坐标。

随后对给定目标事件 `event`，定义两个查询上下文：
- `hit = (event,)`：本轮命中目标事件；
- `active = (event, r.next_body)`：本轮命中目标事件，**且**结束后还会继续下一轮。

### 2. BFS 构图与路径搜索

`Growth.prove(p)` 按以下顺序执行：

1. **边界快速剪枝**：若 `hit` 不可满足，直接返回 `ZERO`（`infeasible event`）；若 `active` 不可满足（命中后必退出），直接返回 `ONE`（`no return after event`）。
2. **起点与上界**：
   - 在 `active` 下用 `keep()` 找出所有严格递增的坐标集合 `strict`（满足 $\Delta F \ge 1$）；
   - 在 `hit` 下用 `Sizes.ranges()` 求出所有 `possible` 坐标的绝对值上界 `self.caps`；
   - 在 `hit` 下筛出所有单变量且非负（$F \ge 0$）的坐标作为合法前驱节点 `sources`（限制单变量避免组合爆炸）。
3. **BFS 扩展增长边**：从 `frontier = strict ∩ sources` 出发，每一轮批量查询 `active` 下的增长边：

$$
64 \cdot \Delta b \ge a \qquad (a \in \text{frontier},\; b \in \text{possible}).
$$

   允许 64 倍常数因子，使增长边对常数缩放不敏感；新到达的 `sources` 节点加入下一轮 `frontier`。
4. **最强路径提取（`walks(edges, strict)`）**：对每个可达终点保留最强的单条路径：
   - 若路径上出现重复顶点（正收益环，如 `i -> i` 或 `i -> s -> i`），定义 `degree(path) = inf`（指数增长），反推出 `logarithm(span)`；
   - 否则 `degree(path) = len(path)`（记为 $p$），反推出 `root(span, p)`，即 $O(B^{1/p})$。
5. **额外导出整轮费用上界（`event == TRUE`）**：当分析整个循环时，若某严格递增坐标在 `hit` 下还满足 $x \le 0$（或 $x \le -1$），则 `positive_part(cap - init)` 可作为本次激活次数的符号上界（未必等于真实执行次数），存入 `p.weights` 供外层势能支付复用。

### 3. `caps`（绝对值上界）与 `spans`（位移宽度）的严格区分

在 `Growth.refine()` 中，对于没有绝对值上界 `caps` 的坐标（例如入口值本身可能很大但增量很小），会额外查询相对于入口的位移宽度：

$$
\text{width}(F) = \max(0,\; F_{\text{cur}} - F_{\text{init}}).
$$

位移宽度存入 `self.spans` 后足以驱动 `integrate()` 推出增长图界；但源码明确注释：**位移宽度并不约束坐标本身的绝对大小**，因此**不能**被用于几何收缩（需要距离到 0 的绝对值）或重置分段预算。

---

## 二、增长图的四类增强（`Growth.refine`）

`refine()` 按两层条件触发后续增强：在 `self.order not in (ONE, LOG)` 时尝试大步长缩放与几何收缩；在 `self.order != ONE` 时仍会尝试 `seeds()`，并在存在乘积或商关系（`p.sizes.roots` 非空）时尝试 `products()`（即便当前已得到 `LOG`，仍可能借此导出参数界或进一步收紧为 `ONE`）：

### 1. 大步长缩放（`divisors`）

当某终端坐标的跨度 `span` 超过线性（`not within(span, N)`）时，用 `Sizes.divisors(active, ...)` 检查起点坐标的步长是否至少是规模的某次幂（如 $\Delta F \ge c \cdot n^d$）。若成立，将终端跨度除以 $n^d$（`quotient(span, d)`）后再开根。

### 2. 参数化步长与固定比例一步常数界（`Growth.seeds`）

对于嵌套循环（`r.parent.kind == 'loop' and not r.at_test`），内层步长可能取决于外层状态变量（如 `j += i`）：

- 收集内层修改语句依赖的外层入口表达式 `candidates`，连同 `p.init[f]`、`p.at_entry(p.inc[f])`（把步长表达式在入口态重放一次，只用作候选采样，不直接当假设）；
- 在 `active` 下由 Z3 验证统一正下界：$|v| \le C \cdot \Delta f$（$C = \text{circuit.coefficient}$，默认 1024）；
- **固定比例常数界**：如果还能在 `hit` 下直接证出终端位移 $x_f - \text{init}_f \le C \cdot (1 + |v|)$，则无需分别放缩跨度与步长（避免丢失相关性），可给出 `ONE` 常数界；
- **导出参数界**：对有限阶路径（`d != inf`）调用 `integrate(..., factors=(v,))`，生成 `PowerBound(span, degree, factors, startup)`，含义为：

$$
\max\bigl(0,\; H - O(\text{startup})\bigr)^{p} \cdot \prod_{d \in \text{factors}} (1 + |d|) = O(\text{span}).
$$

`PowerBound` 随 `Contract.growth` 存下，供外层做级数求和。

### 3. 乘积与商驱动的高阶增长（`Growth.products`）

当循环控制流涉及乘积 $P = x_1 \cdots x_k$ 或整数商 $q = \text{trunc}(a / b)$（可推出必要条件 $|q| \cdot |b| \le |a|$，注意反向不成立）时，不仅可把 $|P|$ 当作预算上限，还可当作单步进度下界：

1. **单因子增长排名（`Growth.ranks`）**：对任意表达式 $t$，在 `hit` 下检验是否有已证增长路径 $f$ 满足 $|x_f| \le C(1 + |t|)$（或到入口的距离 $|x_f - x_{f,0}| \le C(1 + |t|)$）。虽然增长坐标 $f$ 本身在任意宽度区间上都有密度界，但通过上式转移到 $t$ 时，导出的是**小值集合** $|t| \le u$ 的命中次数上界（对级数求和器已经足够），记为 `ranks[t] = d`（允许倒序、间断命中和正负号变化）：

| 增长类型 | 满足 $|t| \le u$ 的命中次数上界 |
|---|---|
| 有限 $d$ 阶多项式增长（$d \ge 1$） | $O\bigl(1 + u^{1/d}\bigr)$ |
| 指数增长（`d = inf`） | $O\bigl(\log(2 + u)\bigr)$ |

2. **零因子安全检查**：不无条件消去可能为零的因子。若某因子在 `hit` 下不能证出 `x != 0`，必须满足 `ranks[x] > 0`（从而零值至多出现 $O(1)$ 次），才允许排除零值后继续推理（并强制 `startup = ONE` 计入例外命中）。
3. **两类独立下界（`Growth.product_rates`）**：
   - 常规乘积下界：总指数为各增长因子排名之和 $\sum d_j$；
   - **因子和支配规模**：若因子个数 $\ge 2$ 且次大排名非零，检验 $1 + \sum |x_j|$ 是否支配当前规模的 `scale` 次幂；若成立，每轮至少有一个因子达到该尺度（哪怕每轮是不同因子），为避免重复计数，扣去最大排名 `sum(degrees[:-1])` 并给跨度除以 `scale`。
4. **反推或叠加**：若乘积上界 `span` 已知，直接推出 `root(budget, d)`（并导出 `PowerBound`）；若还能证明某严格坐标每步增量至少被 $|top|$ 控制（`|top| <= C * inc[f]`），则沿该坐标的增长链再把次数加 `extra = d`。

### 4. 几何收缩（`Growth.contraction`）

详见 [recursion-and-bounds.md](recursion-and-bounds.md)。

---

## 三、跨层参数化级数求和（`asympta/transitions/series.py`）

当外层循环调用子循环（`Progress.pay_child`）或评估费用（`Progress.pay`）时，除了尝试势能支付，还会调用 `sum_costs()` 对子层传来的 `PowerBound`（以及 `cost_bounds()` 从乘积关系中反推出的单次费用上界）做级数累加。

### 1. 无需时间单调性的重排证明

外层循环里，分母因子（如 `i`、`s` 或倒序的 `n - i`）未必按时间顺序单调递增，甚至可能是多个因子的乘积。`sum_costs()` 采用与顺序无关的密度重排论证，并按因子增长类型分别处理：

- 用外层增长图的 `growth.ranks()` 算出分母里每个变化因子的增长指数 $d_j$（未证明增长的因子取 $d_j = 0$，仅按常数下界 `1` 处理）；
- 对有限阶因子（$0 < d_j < \infty$），满足 $1 + |x_j| < t^{d_j}$ 的命中至多 $O(t)$ 次；有限多个此类集合的并集依然只有 $O(t)$ 次；因此把命中按 $\min_j (1 + |x_j|)^{1/d_j}$ 从小到大重排后，第 $k$ 个位置满足 $\prod_j (1 + |x_j|) = \Omega(k^{\sum d_j})$——不需要因子独立，也不需要同向单调；
- 若存在指数增长因子（$d_j = \infty$），满足 $|x_j| \le u$ 的命中至多 $O(\log(2 + u))$ 次，重排后第 $k$ 项呈指数级增长，其倒数级数收敛，直接归入下文 $e = \infty$ 的收敛情形。

### 2. 幂级数求和与跨多层透传（`sum_power`）

对单次费用 $O\bigl(\text{startup} + \text{span}^{1/p} \cdot k^{-e/p}\bigr)$ 累加 $T$ 次（`times` 为外层事件命中次数）：

| 条件 | 更新后的 `span'`（仍保留 `degree = p`） | 展开后的渐近阶（另加 $T \cdot \text{startup}$） |
|---|---|---|
| $e < p$ | $\text{span} \cdot T^{p - e}$ | $O\bigl(\text{span}^{1/p} \cdot T^{1 - e/p}\bigr)$ |
| $e = p$ | $\text{span} \cdot (\log T)^p$ | $O\bigl(\text{span}^{1/p} \cdot \log T\bigr)$ |
| $e > p$ 或 $e = \infty$ | $\text{span}$（不变） | $O\bigl(\text{span}^{1/p}\bigr)$ |

如果有部分因子在当前外层保持不变（通过 `growth.parameters()` 验证了统一外层下界），它们会保留在 `remaining` 中，继续打包成新的 `PowerBound` 向上透传给祖父循环。

### 3. 双界交点分段求和（`sum of clipped inverse powers`）

若**同一项费用**在所有命中上同时被一个慢衰减界 $U / k^a$（$a < 1$，含单次常数峰值 $a = 0$）和一个快衰减界 $V / k^b$（$b > 1$）控制，`sum_costs()` 在两者交点 $k^* = (V / U)^{1/(b - a)}$ 处切分求和：

$$
\sum_{k=1}^{T} \min\!\left(\frac{U}{k^a},\; \frac{V}{k^b}\right) = O\!\left(U^{1 - w} V^{w}\right), \qquad w = \frac{1 - a}{b - a}.
$$

这在给定两份上界的基础上构造出一个更紧的候选上界，常用于「前几步受单次峰值截断、后面按高次倒数收敛」的混合开销。

### 4. 参数化能力的已知边界

当前参数化增长图与级数求和仍有明确的能力边界：

- **指数增长不导出 `PowerBound`**：`growth.py:172` 明确限定 `if factors and d != inf`，即自增长环（对数界路径）不会把外层参数打包成 `PowerBound` 传给外层；
- **分母排名不普遍保留外层参数**：`series.py` 计算外层分母增长排名时，只记录相对命中次数的增长阶，不会在多层嵌套中普遍保留增长速度里的更外层参数因子。

两个代表性边界案例如下：

| 程序结构 | 当前分析结果 | 理论紧界 | 原因 |
|---|---|---|---|
| `for (int i=1; i<=n; ++i) for (int j=i; j<=n; j*=2) tick();` | $O(n \log n)$ | $\Theta(n)$ | 指数增长路径未导出参数界 |
| `for (int i=1; i<=n; ++i) for (int j=i; j<=n; j+=i) for (int k=j; k<=n; k+=j) tick();` | $O(n^2 \log n)$ | $\Theta(n \log^2 n)$ | 中层分母排名未保留最外层步长参数 `i` |

---

## 四、有限次重置分段（`asympta/transitions/resets.py`，实验性机制）

当某目标事件的基础增长图只得到 `N` 或 `UNKNOWN`（且 `event != TRUE`、`enable_resets=True`）时，`Progress.bound()` 会调用 `resets.refine()`：

1. **寻找被破坏的单坐标进度**：只检查**单变量**（`len(f) == 1`）且不在 `monotone` 中的坐标，在 `active` 下筛选 $\Delta f \ge 1$、在 `hit` 下满足 $f \ge 0$ 且有上界 `limited[f]` 的候选。
2. **区分倍增与单位增长**：
   - 若在 `active` 下还满足 $\Delta f \ge f$（`doubling`），每段最多 $O(\log \text{limited}[f])$ 次，不需要额外共享总预算；
   - 否则（`unit` 增长），必须在已有全局线性界 `caps`（满足 `within(v, N)`）中找到共享支付坐标 `p`，满足 `active` 下 $\Delta p \ge f$。
3. **求失效次数并分段合成**：定义失效事件 `bad = next_body ∧ (inc[f] < 0)`，调用基础增长图 `a.count(bad)` 独立求界 $d$（要求严格次线性且有界，不递归调用重置分析以防循环论证）：
   - 倍增情形：`segmented(d, True)` 给出 $O(\max(1, d) \cdot \log B)$；
   - 单位增长情形：`segmented(d, False)` 由柯西不等式给出 $O(\sqrt{\max(1, d) \cdot n})$；
   - **共享几何尺度特例（`shared_scale`）**：若单位增长且重置仅 $O(\log n)$ 次，额外寻找一个在每次重置 `bad` 时都至少翻倍的时钟坐标 `u`（`u >= 1 ∧ Δu >= u`），若每次重置时总支付 `p <= 64 * u`（说明各段预算按几何级数递增，总和被最后一段主导），可直接再把 $O(\sqrt{n \log n})$ 收紧到 $O(\sqrt{n})$。

### 局限与定位

重置分段在源码与主线审查中被明确定位为**实验性辅助机制**：只处理单变量 $p = 2$ 单位增长配线性总预算或单变量倍增环；不支持任意长度 $p \ge 3$ 链分段、多坐标联合重置或重置事件自身再分段。
