# 反复迭代与父子双向反馈

核心源码：`asympta/transitions/closure.py`、`asympta/transitions/progress.py`、`asympta/engine.py`。

由于「变量规模上界」和「循环执行次数」存在双向依赖（规模界给增长图提供跨度，次数界给前缀累加提供乘数），Asympta 设计了**内外两层迭代闭环**：
- **内层闭环（`Closure.run`，最多 12 轮）**：在单个循环内部让规模界、增长图、位移累计和前缀和互相收紧；
- **外层闭环（`Engine.children`，最多 12 轮）**：在嵌套循环之间把子摘要回传给父循环，再带着强化后的父循环头上下文回访前面的子循环。

---

## 一、内层闭环：`Closure.run()` 的完整工作流

每个循环区域在 `Engine.region()` 中先完成 `Progress.__init__`（构建坐标库、跑 `header()` 与 `directions()`）与 `loop_bound()`，随后调用 `loop_sizes(progress, live, stats)` 进入 `Closure.run()`。

### 1. 初始化阶段（`Closure.__init__`）

- 收集需要跟踪的线性形式 `self.forms`：初始包含所有控制流相关的变化单变量；
- 复用静态 `prepare()` 留下的 `r.contract.relation`（若没有则现场新建 `LoopRelation` 并调用 `rel.step(p.z, ())` 求单步仿射包）；
- 调用 `install(rel.rows)`：
  1. 将仿射等式中的位移列和源状态列归一化后加入 `self.forms` 并注入 `p.coords.extend()`；
  2. 记录组合源项 `self.terms`（即 $C \cdot X$，用于后续直接界定 $C \cdot S$）；
  3. 构造前缀对象 `rel.head = rel.prefix(r.pre)` 并把前缀等式与事实 `strengthen(..., at_header=True)` 写入循环头；
  4. 对新注入的居中坐标用 `inductive()` 检验回边非负性。

### 2. 最多 12 轮的收敛循环

```mermaid
flowchart TD
    S["进入 Closure.run()<br/>若已有新 epoch（来自子摘要回传），先执行 refine_step()"] --> R["轮次开始（最多 12 轮）"]
    R --> REC["若 p.epoch > 0：p.reconsider()<br/>重算 directions，清 queries / payments / memo，重算 loop_bound"]
    REC --> PROJ["前缀步数直接投影<br/>用 Sizes 查 rel.head.steps 界，尝试收紧 p.whole"]
    PROJ --> F["同时收集三类新事实：<br/>scalar() + weighted() + sums()"]
    F --> CHK{"facts 是否为空？"}
    CHK -- "为空（收敛）" --> EXIT["跳出循环"]
    CHK -- "非空" --> STR["p.strengthen(facts, at_header=True)<br/>epoch++，进入下一轮"]
    STR --> R
    EXIT --> POST["收尾：materialize_exit() → terminal() → charges() → 导出 outputs 单调方向"]
```

每轮收集的三类新事实各司其职：

#### (1) `scalar()` → `step_bounds()`（混合增量、赋值重置与后缀位移）

对 `self.forms` 中每个跟踪坐标 `g`，同时查询两类单步目标：
- **位移（`displacements`）**：$\Delta g = g_{\text{post}} - g_{\text{pre}}$；
- **直接赋值（`replacements`）**：`ite(g_post != g_pre, g_post, 0)`（当某步直接赋值 `x = expr` 而非累加时，只需界定 `expr` 本身）。

对位移项调用 `Progress.accumulate(delta, order, changes, split)`，它会把「幅度分桶累计（`Sizes.accumulate`）」与「势能支付（`Progress.pay`）」取更紧者。

**处理混合增量与赋值的后缀上界（`suffixes`）**：如果某变量既可能被直接赋值、又可能被累加（导致单看位移和单看赋值都无界，比如循环里某分支 `x = i`，另一分支 `x += 1`），`step_bounds()` 遍历 `p.sizes.ceilings()` 的各个阶天花板 `cap`：
- 概念上，考虑最后一次满足 $|g_{\text{post}}| \le \text{cap}$ 的步骤，只需覆盖该步骤之后的所有后缀增量；
- 实际实现并未显式定位那最后一步，而是保守地把**所有**满足 $|g_{\text{post}}| > \text{cap}$ 的步骤的变化量累加起来（构造 `tail = ite(|g_post| > cap, Δg, 0)`，求其累计上界 `charge`），以此覆盖最后一次落在阈值内之后的后缀位移，最终发布为析取事实 `(or (<= |g - g0| cap_total) (<= |g| cap_total))`。

#### (2) `weighted()`（跨层带权位移，实验性机制）

当父循环内包含子循环，且子循环在 `charges` 中导出了组合坐标 `g` 的单步变化率 `rate` 和覆盖事件计数 `counts` 时：
- 父循环先从自身单步变化 `g_post - g_pre` 中**减去**所有子循环在激活条件下的带符号位移 `ite(child.enter, charge.delta, 0)`，得到**残差 `residual`**；
- 在父循环真实转移下单独检查残差是否为 `0` 或有界（这一步非常关键：如果父循环在子循环之后重置了游标，残差就不为 `0`，避免误把重置当成保留）；
- 将残差费用加上各子循环的「命中次数（经 `pay_counts` 与 `pay_child` 摊还收紧）$\times$ 单步变化率」，写回父循环头。

#### (3) `sums()`（仿射前缀和与事件计数反馈）

在 `r.back` 下检查每个组合源项 $C X$（`self.terms`）的符号（`<= 0` / `>= 0`）与规模上界 `rates`，导出三类前缀事实写回 `rel.head`（并同步写进 `rel.exit`）：
- $|C \cdot S| \le O(\text{rate}(CX) \cdot K)$（保留分量间抵消，如 $x - 7y$）；
- 每个事件命中数 $H_e \le O(\text{bound}(e))$；
- 总回边步数 $K \le O(\text{whole})$。

### 3. 闭环退出后的四项收尾

1. **`materialize_exit()`**：如果静态 `prepare()` 阶段没找到全局下降秩函数（因此未建出口摘要），但局部增长图在当前调用上下文下证出了 `p.whole[0] is not None`，此时动态补调 `rel.complete()` 生成局部出口摘要 `r.contract.local` 并标记 `r.contract.finite = True`（统计 `local_exits`）；
2. **`terminal()`**：针对异常退出（`guard ∧ ¬back`）那单独一步的变化量，单独求上界写入 `r.contract.local`，不强求异常步满足回边仿射等式；
3. **`charges()`**：若本循环是嵌套子循环且有计数摘要，用 `keep()` 找出覆盖每个坐标非零变化的事件守卫 `cover`，打包 `Charge(delta, rate, counts)` 暴露给父循环的 `weighted()`；
4. **出口单调方向**：检查 `outputs[k] >= / <= initial[k]`，追加到 `r.contract.local`。

> **注意**：内层闭环的 12 轮迭代中**不会**重跑 `rel.step()` 单步仿射包；单步仿射包只在初始化跑一次，以及外层闭环收到子循环新摘要触发 `Closure.refine_step()` 时才增量重跑。

---

## 二、外层闭环：`Engine.children()` 的父子双向反馈

在 `Engine.body()` 分析完当前循环自身之后，由 `Engine.children()` 按源码顺序调度所有直接子区域，并执行最多 **12 轮**父子双向反馈：

### 1. 源码顺序与隔离不变量（为什么绝不重放 `p.context`）

假设父循环体内依次有两个兄弟子循环 `child_1`（先执行）和 `child_2`（后执行）：

```cpp
int left = n;
for (int i = 1; i <= n && left > 0; ++i) {
    for (int k = 0; k < i * i; ++k) tick();          // child_1：依赖 i 的上界
    for (int j = 0; j < i && left > 0; ++j) --left;  // child_2：消耗 left
}
```

源码里通过以下因果隔离约束防止跨兄弟泄露：
- 每轮外层迭代开头，都把子循环入口上下文重置为 `ctx = (*start_header, r.guard)`，不重放父循环的 `p.context`——因为 `p.context` 里包含后面 `child_2` 的出口摘要，直接传给 `child_1` 会造成因果倒置；
- 只有真正通过归纳验证的**循环头不变量 `p.header`** 才能回流到最早的 `child_1`；
- 当前轮中，每扫完一个 `child`，才把它的 `child.guarded(general ∪ local ∪ final_fact)` 追加到 `ctx`，按源码顺序往后传给下一个兄弟。

### 2. 子循环缓存复用与 `Progress.resume()`

每轮遍历到 `child` 时，检查是否已有缓存结果 `old = self.results.get(child)` 与 `prior = self.loops.get(child)`：
- **直接复用条件**：`set(start).issubset(prior.header)`（新入口上下文没有带来超出旧循环头的新事实），直接沿用 `old`，避免重复求解；
- **回访精化（`Progress.resume(solver, incoming)`）**：
  1. 在全新的 `RegionSolver` 中，先检查 `delta = incoming - prior.header` 是否真的强于旧 `header`（若 `not solver.refuted(self.header, delta)` 说明旧循环头已经蕴含新条件，直接返回 `False` 复用旧结果）；
  2. 先用新入口重跑 `header()` 证明入口归纳成立，再恢复原有上下文并把新增事实 `strengthen(..., at_header=True)`；原有已证的阶 `proofs` 与前缀界 `prefix` 保留，不从头重算；
  3. 回到父循环后，`p.accept_child(child, scoped, revisited)` 清空过期支付缓存、装入子摘要并再次触发 `loop_sizes()` → `Closure.refine_step()`（重验入口相对不等式 `x >= init` 并增量重跑 `rel.step()`）；
  4. 若整轮扫完后 `len(p.header) == len(start_header)`（父循环头没有新增任何归纳事实），外层闭环收敛退出。

目前递归调用 `Region('rec')` 不存进 `self.loops`，因此不参与这套父子循环回访机制（仅走通用/局部调用摘要）。

---

## 三、截断边界：`depth(n)` 撞上 12 轮上限的代码级原因

考虑如下程序（`depth(n)` 经递归分析证出 `O(log n)`）：

```cpp
int s = 0, lim = n;
for (int i = 1; i <= n && s < lim; ++i) {
    lim = depth(n);
    s += i;
    tick();
}
```

1. **析取卡住直接推导**：因为初值 `lim = n`，循环体内赋值为 `lim = depth(n) = O(log n)`，`step_bounds()` 发布的替换事实保留了入口基例 `(or (= lim n) (<= |lim| O(log n)))`，仅靠 `s < lim` 无法直接推出 `s = O(log n)`，只能先推出 $s < n \Rightarrow K = O(n^{1/2})$。
2. **幅度分桶推动继续收紧**：如果不启用 `Sizes.accumulate()` 的幅度分桶，单看 `s <= K * max(i) = n^{1/2} * n^{1/2} = n` 会直接停在 $O(\sqrt{n})$。启用分桶后，计算 `s += i` 位移时分析器把增量 `i` 按阈值 `O(log n)` 拆成两桶：
   - **大步桶（`i > O(log n)`）**：Z3 证出只要某轮 `i > O(log n)`，本轮执行 `lim = depth(n) <= O(log n)` 和 `s += i` 之后必有 $s' \ge i > \text{lim}'$，下一轮循环条件必假（`no return after event`），因此大步最多发生 **1 次**；
   - **小步桶（`i <= O(log n)`）**：最多发生 $K$ 次，每次贡献至多 $O(\log n)$。

$$
s \;\le\; 1 \cdot \text{old\_bound}(i) \;+\; K \cdot O(\log n).
$$

3. **奇偶轮交替，每 2 轮折半一次**：因为 `old_bound(i)` 滞后于当前循环次数 $K$ 一轮，在递归摘要回传后的 12 轮内层闭环中，实际逐轮得到的循环次数界如下：

| 轮次 | 实际得到的循环次数界 $K$ | 本轮主导项说明 |
|---|---|---|
| 1 | $n$ | 尚未完成首次增长图收紧 |
| 2–3 | $n^{1/2}$ | 第 2 轮由 $s < n$ 开根得 $n^{1/2}$；第 3 轮小步桶给出 $s \le n^{1/2}\log n$ |
| 4 | $n^{1/4}\log^{1/2}n$ | 对 $s \le n^{1/2}\log n$ 开根得带 $\log^{1/2}$ 的界；同时大步桶滞后给出 $s \le n^{1/2}$ |
| 5 | $n^{1/4}$ | 对 $s \le n^{1/2}$ 开根消去 $\log$；小步桶给出 $s \le n^{1/4}\log n$ |
| 6 / 7 | $n^{1/8}\log^{1/2}n$ / $n^{1/8}$ | 同上交替收紧 |
| 8 / 9 | $n^{1/16}\log^{1/2}n$ / $n^{1/16}$ | 同上交替收紧 |
| 10 / 11 | $n^{1/32}\log^{1/2}n$ / $n^{1/32}$ | 同上交替收紧 |
| 12 | $n^{1/64}\log^{1/2}n$ | 触及 12 轮上限截断（共折半 6 次，停在偶数轮） |

从抽象解释视角看，这是固定 12 轮截断（而非形式化加宽算子）带来的典型现象。若把初值改为 `lim = 1` 消除入口处的 `n` 析取，闭环即可在有限轮内收敛到真实阶 $O(\sqrt{\log n})$。
