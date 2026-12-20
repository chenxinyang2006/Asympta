# Asympta 文档导览

如果你第一次了解这个项目，**最推荐先翻一遍 [项目讲解幻灯片](../slide/slide.pdf)**——它按「问题设定 → 整体设计 → 四大核心机制」的顺序配了真实 UI 截图和具体例子，读起来最快。

本目录按模块把幻灯片背后的原理和实现细节拆成了 6 篇独立文档，方便按需查阅：

| 文档 | 内容 | 对应源码 |
|---|---|---|
| [architecture.md](architecture.md) | 整体架构、前端建模、三大领域与八项核心能力、支持边界 | `asympta/frontend/`、`asympta/core/`、`asympta/engine.py` |
| [growth-graph.md](growth-graph.md) | 增长图画法与读法、跳过路径证明、参数化级数求和与有限次重置 | `asympta/transitions/growth.py`、`series.py`、`resets.py` |
| [affine-invariants.md](affine-invariants.md) | 归纳不等式、SMT 反例采样 + 消元找仿射等式、前缀累加与局限 | `asympta/invariants/affine.py`、`header.py`、`transitions/loops.py` |
| [iteration-and-feedback.md](iteration-and-feedback.md) | 单循环 12 轮局部闭环、父子循环 12 轮双向回访与截断反例 | `asympta/transitions/closure.py`、`asympta/engine.py` |
| [potential-amortization.md](potential-amortization.md) | 单层与跨层势能的分界、5 条费用导出通道、候选池支付与易漏场景 | `asympta/transitions/progress.py`、`loops.py`、`growth.py` |
| [recursion-and-bounds.md](recursion-and-bounds.md) | 表达式规模代数推导与传播、几何收缩、单链递归与分治递归树 | `asympta/bounds/`、`transitions/frames.py`、`recurrence.py` |

## 源码目录速查

```text
asympta/
├── frontend/      # Clang AST 解析、按求值顺序构造单步状态转移
├── core/          # Region 区域树、契约摘要、变量依赖与 Z3 封装
├── bounds/        # 规模界代数：阶运算、乘除消去、开根与尺度换算
├── invariants/    # 仿射等式发现（CEGIS + 消元）、循环头归纳与坐标模板
├── transitions/   # 增长图、几何收缩、级数、重置、势能支付、前缀与递归树
└── engine.py      # 区域调度、父子反馈闭环、逐行费用合成与 CLI 输出
```
