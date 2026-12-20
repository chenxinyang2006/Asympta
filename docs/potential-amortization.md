# 跨层势能摊还

核心源码：`asympta/transitions/progress.py`（`pay`、`pay_child`、`project_count`、`pay_counts`）、`asympta/transitions/loops.py`（`project`）、`asympta/engine.py`。

在代码结构里，势能摊还直接建在 `Progress` 类上——它和**增长图共享同一套坐标库 `Coordinates`、单调方向筛选 `self.possible` 与规模上界 `caps`**，而与仿射包只是「松耦合的供料关系」。

---

## 一、单层「势能」vs 跨层变动费用

在分析过程中，`Progress.accumulate()` 推导变量累计位移时也会尝试调用 `Progress.pay()`，因此单层循环并非与 `pay()` 完全绝缘；另一方面，跨层嵌套循环也可以通过普通乘法合成、参数化级数求和等途径得到紧界。但从**典型案例的最终证明来源**来看，两类直觉上常被归为「势能分析」的程序分工清晰：

| 典型案例 | 最终证明来源 |
|---|---|
| **单层多路归并、单层入 3 弹 1**（每步费用 $= 1$） | 主要由**增长图 + 仿射新坐标**直接证出 $O(n)$：二路归并命中默认坐标 `i + j`；三路归并由仿射包提取 `(i+j+k-entry)`、单层入 3 弹 1 提取 `(4*i-st-entry)`，随后由增长图直接界定 $O(n)$ |
| **嵌套双指针、嵌套单调栈**（每步费用为变动的 $w_t$） | 外层与内层分别求界相乘只能得到 $O(n^2)$，最终依赖 **`Progress.pay()` 势能支付**把内层变动的单次执行次数 $w_t$ 投影给外层，由外层单调势能增量买单压回 $O(n)$ |

---

## 二、第一步：子循环如何把执行次数导出成符号费用 $w_t$？

内层循环要让外层能为它买单，必须先把「单次激活跑了多少次」导出成外层状态上的符号表达式。源码里共有 **5 条费用导出通道** 互相兜底：

### 通道 1：静态单变量严格位移（`loops.py:project` → `r.contract.weights`）

在全局 `prepare()` 阶段，对所有无前测副作用（`not r.test_writes`）且输出被外层读取的循环执行 `project()`：
- 用 `keep()` 找出在 `r.facts ∧ r.guard` 下单调递增或递减的变量 `monotone`（同时导出输出相对入口的单调性、与常量上限的夹逼 `x' >= min(x, b)`、以及与局部时钟变量的相对位移 `a * Δx <= Δy`）；
- 进一步筛出每步都严格变化（`post != pre`）的变量：全路径严格者导出 `diff = out - init`（或反号）；仅在回边严格者导出 `diff + 1`（覆盖最后一次退出步）；
- 对单调栈的内层 `while`，栈长 `st` 每步严格减 1，直接导出费用 `w = st_before - st_after`；对嵌套双指针的内层 `while`，`j` 每步严格加 1，直接导出 `w = j_after - j_before`。

### 通道 2：标准区间长度（`progress.py:loop_bound` → `progress.weights`）

对范围循环（`r.range_length`），直接把 `positive_part(range_length)` 加入 `weights`。

### 通道 3：增长图整轮符号上界（`growth.py:prove` → `progress.weights`）

在分析整个循环（`event == TRUE`）时，若某严格递增坐标在 `hit` 下满足 $x \le 0$（或 $x \le -1$），增长图会自动把 `positive_part(cap - init)` 加入 `p.weights`（再并入 `r.contract.weights`）。这条通道只依赖入口表达式 `init` 而不依赖出口 `outputs`，因此即便内层循环变量本身是局部变量（例如 `for (int k = 0; k < i; ++k)`），仍可通过 `k - i` 导出关于外层变量 `i` 的符号费用上界。

### 通道 4：仿射摘要事件计数（`loops.py:LoopRelation` → `r.contract.counts`）

对于内部带分支、没有单变量每步必动的子循环，静态 `prepare()` 或闭环末尾的 `materialize_exit()` 会为每个事件导出符号总计数 `counts[e]` 以及绑定该计数与状态位移的仿射等式。外层在 `engine.py` 中调用 `p.pay_counts(child.enter, {q.count: q.order})`，由 Z3 借助子循环的仿射等式直接把 `count` 与外层状态变化挂钩。

### 通道 5：组合坐标跨层计数投影（`progress.py:project_count` / `_project_count`）

这是支持**多层嵌套接力**的通用兜底通道（不仅能导出直接事件的 0/1 计数，还能把孙循环的 `q.count` 作为 `weight` 继续向上累加）：

- 构造单步费用 `step = ite(guard, weight, '0')`；
- 遍历子循环自身的全部单调候选坐标 `self.possible`（要求坐标涉及的所有变量都对外层可见，即在 `r.outputs` 中且不在 `r.failed` 前测写入集里）；
- **关键区别**：与 `pay()` 不同，向上导出总计数时**不允许最后一步越界**，因此直接在无 `next_body` 限制的完整循环体上用 `keep(z, (), ...)` 验证：

$$
\Delta F \ge \text{step} \qquad (\text{覆盖正常步、跳过步、零费用步和提前退出步}).
$$

- 为本次激活的真实累计次数分配（并在迭代精化中复用）同一个 fresh 符号 `count`（防止反复新建符号导致父循环不收敛），向 `r.contract.local` 写入两条跨层契约：

$$
0 \le \text{count} \le F_{\text{exit}} - F_{\text{entry}}, \qquad \text{count} > 0 \implies F_{\text{entry}} \le B
$$

  （第二条只在证出每次正付费步之前 $F \le B$ 时导出：因为首次正付费前 $F$ 也不下降，所以正总费用必然蕴含入口 $F_{\text{entry}} \le B$）。

---

## 三、第二步：外层轻量势能支付（`progress.py:Progress.pay`）

外层拿到子循环的符号费用列表 `weights`（及参数界 `bounds`）后，`Progress.pay(enabled, weights, bounds, limits, peak, export)` 按以下四步求总费用上界：

1. **单次峰值界（`limits`）**：在 `hit = (enabled,)` 下调用 `Sizes.ranges()` 求出每项费用 $w_i$ 单次调用的最大阶 `limits[i]`（即末步峰值 $w_{\max}$）。
2. **批量验证 64 倍支付条件**：从外层已通过回边单调筛选（`directions()` 保证 `r.next_body` 下 $\Delta F \ge 0$）的候选坐标 `self.possible` 中，批量问 Z3 哪些坐标能覆盖费用：

$$
64 \cdot \Delta F \ge w_i \qquad \text{在 } (\text{enabled} \land r.\text{next\_body}) \text{ 下恒成立}.
$$

   乘 `64` 允许常数倍透支（常数吸进大 $O$）。以单调栈为例，候选池默认模板已含 $\Phi = i - |\mathrm{st}|$：每轮弹栈使 $|\mathrm{st}|$ 减 $w_t$、`push_back` 加 1、`++i` 加 1，恰好满足 $\Delta(i - |\mathrm{st}|) = w_t$，通过 Z3 检验后被选中。
3. **两级跨度求和 + 单独补末步峰值**：
   - **常规跨度**：若支付坐标已有全局绝对值上界 `caps[f]`，直接提供界 `total(limits[i], caps[f])`；
   - **正付费区间跨度优化（`positive charges paid by`）**：如果单次峰值 `limits[i]` 仍严于当前最优界，只在**实际发生正费用**的条件下 `positive = (enabled, w_i > 0)` 重新求支付坐标 `self.x[f]` 的范围 `spans`：
     - 理由：全程单调性仍保证首次正付费与末次正付费之间的所有中间步骤都不倒退，因此只需界定**首次与末次正付费之间的跨度**；最后一次付费允许越界或提前退出，由 `limits[i]` 单独支付。这一优化可处理「只在 `k <= n` 时花钱、之后空转到 $n^2$」的嵌套结构，将其从 $O(n^2)$ 收紧到 $O(n)$。

$$
\sum_{t=1}^{T} w_t \;\le\; 64\big(\Phi_{\text{末次正付费}} - \Phi_{\text{首次正付费}}\big) + w_{\max}.
$$

4. **与级数求和同场竞争**：`pay()` 末尾还会调用 `series.py:sum_costs()`，把势能支付的结果与参数化级数求和的结果自动取更紧者，并把未消去的外层因子打包回传给祖父循环。

---

## 四、设计取舍与易漏边界

经典自动均摊资源分析（如 AARA / PLDI'15）通常为每个程序点设置带待定系数的线性/多项式势能模板 $\Phi_L = \sum a_i x_i + b$，利用 Farkas 引理转成全局线性规划（LP）一次性求解系数。

Asympta 选择的是**更轻量的「坐标池筛选 + Z3 验证」路线**：不引入 LP 求解器，直接复用增长图的坐标池与仿射包提取的方向，能无缝接入 `QF_LIA` 符号状态与非均匀分支；但也带来 4 类明确的易漏（miss）边界（漏掉时安全退回保守的「外层次数 $\times$ 内层单次界」）：

1. **状态不可见**：当驱动内层推进的状态依赖数组元素内容，或仅存在于子循环局部变量中且既不进入 `outputs`（限制了出口位移投影）、又无法通过入口相关坐标在增长图中导出符号上界时，外层无法获取可用费用；
2. **分支计数与状态脱钩**：内层每步都跑，但只有未知条件分支里扣费，既无单变量必动，又无仿射等式把该分支命中数绑到状态位移上；
3. **势能超出候选池**：所需势能依赖三变量以上或大于 2 的系数，且该线性组合恰好没有出现在仿射等式中；
4. **势能偶发回退**：`directions()` 强要求候选 $\Phi$ 在外层所有回边路径上单调不减（$\Delta\Phi \ge 0$）；若某条极少触发的分支会让 $\Phi$ 偶发下降（哪怕总体依然均摊 $O(n)$），该候选会直接被淘汰。
