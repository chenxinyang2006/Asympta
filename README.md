# Asympta

Asympta 是一个面向 C++17 子集的**静态渐近复杂度上界分析器**。它通过 Clang 提取程序结构与单步状态转移，交给 Z3 做符号推理，在不运行输入代码的前提下，为源码中的每一行（语句、循环条件、步进操作）推导关于单一规模参数 $n$ 的最坏累计执行次数上界，形如 $O(n^a (\log n)^b)$。

> **推荐先看 [项目讲解幻灯片](slide/slide.pdf)**（LaTeX 源码见 [slide/slide.tex](slide/slide.tex)）。这份幻灯片经过反复打磨，配有真实分析界面截图和具体代码拆解，是最容易快速理解项目思路的材料；需要按模块查阅细节和源码位置时，再看 [docs/README.md](docs/README.md)。

## 核心思路与能力

Asympta 把 C++ 源码按循环和递归拆成区域层次树，前端将每个循环体转成带条件的单步状态转移 $X \to X'$，再由三大分析领域在共享 Z3 上下文中互相配合：

| 领域 | 核心能力 | 做什么 |
|---|---|---|
| **规模界分析**（`bounds/`） | 1. 表达式规模推导与传播 | 算出并传递每个变量最大能有多大（乘除、开根与尺度换算），把上界交给增长图和后续循环 |
| **不变量与关系**（`invariants/`） | 2. 归纳不等式 | 用 Z3 证出循环全程始终成立的大小关系，即使跳过部分分支依然成立 |
| | 3. 仿射等式 | 自动发现变量间的线性抵消（如 `x - 7*y`）并提取为新变量，将单轮关系累加到前缀与返回值 |
| **执行次数与费用**（`transitions/`） | 4. 增长图 | 沿变量增长依赖（如 `1 -> i -> s`）反推循环次数，支持参数步长与有限次重置 |
| | 5. 几何收缩 | 处理剩余距离按比例缩小（如折半、二分）带来的 $O(\log n)$ 次数 |
| | 6. 势能摊还 | 用外层总预算为内层变动的单次开销买单（如单调栈、嵌套双指针） |
| | 7. 级数求和 | 内层次数随外层变量变化时（如每次跑 $n/i$），按调和或幂级数累加 |
| | 8. 递归树求和 | 按分支数与子问题缩放求递归总次数并归纳返回值规模；单链递归直接复用增长图 |

详细原理拆解见 [docs/README.md](docs/README.md)。

## 快速开始

在 Linux 上准备 Python 3.10+、`PATH` 中可用的 `clang++` 和系统动态库 `libz3`（命令行工具仅依赖 Python 标准库与上述系统组件）。以下命令均在项目根目录运行：

```bash
python3 -m asympta analyze examples/harmonic.cpp
```

输出的每一行对应一个源码执行点，例如下面这行表示第 8 行第 13 字节列的语句累计执行 $O(n\log n)$ 次：

```text
8:13 stmt         n log            sum over hits with denominator power 1
```

默认入口函数为 `solve`，默认唯一规模参数为形参 `n`（假定 $n \ge 1$，不会自动假设其他形参也在 $O(n)$ 内）。支持从标准输入读源码，也可以指定入口、规模参数、超时预算（默认 30 秒）及 JSON 输出：

```bash
echo 'void run(int m) { for (int i=0; i<m; ++i) {} }' | python3 -m asympta analyze --entry run --size m --json -
```

输出中的 `1` 表示常数阶，`zero` 表示零次，`unknown` 表示未能证明上界。

## 内置示例

[网页工作台](web/README.md)与命令行共用以下示例（网页版支持在线编辑、逐行查看推导理由和导出 JSON）：

| 示例 | 核心现象 | 分析上界 |
|---|---|---|
| [调和级数](examples/harmonic.cpp) | 内层步长随外层下标增大 | $O(n\log n)$ |
| [增长图](examples/growth.cpp) | 两级累加（`s += i; ++i;`） | $O(\sqrt n)$ |
| [仿射关系](examples/affine.cpp) | 消去两个累加量的公共跳变项 | $O(n^2)$ |
| [势能摊还](examples/amortized.cpp) | 跨层变动开销的均摊总费用 | $O(n)$ |
| [递归树](examples/recursion.cpp) | 对半递归中每层的工作累计 | $O(n\log n)$ |
| [参数化增长](examples/parametric.cpp) | 不同步长下的平方根界求和 | $O(n)$ |
| [未知上界](examples/unknown.cpp) | 两处调用分别受 `n` 和未知 `m` 控制 | $O(n)$、`unknown` |

## 项目结构

| 目录 | 说明 |
|---|---|
| [slide/](slide/slide.pdf) | 项目讲解幻灯片（[PDF](slide/slide.pdf) 与 [LaTeX 源码](slide/slide.tex)），**推荐入门阅读** |
| [docs/](docs/README.md) | 按主题拆分的原理文档与源码导览 |
| [asympta/](asympta/) | 分析器核心、Python API 与命令行入口 |
| [examples/](examples/) | 可直接运行的 C++ 示例程序 |
| [tests/](tests/) | 单元测试与回归用例 |
| [tools/](tools/) | 单文件命令行包构建脚本 |
| [web/](web/) | 可选的本地网页工作台与端到端测试 |

## 安装、Python API 与测试

安装到当前环境后可直接运行 `asympta` 命令：

```bash
python3 -m pip install .
asympta analyze examples/growth.cpp
```

也可以在 Python 代码中直接调用：

```python
from asympta import analyze

result = analyze("void solve(int n) { while (n > 0) --n; }")
print(result["lines"][0]["points"])
```

运行全部单元测试，或打包为单文件 CLI（仍需系统装有 Python、Clang 和 `libz3`）：

```bash
python3 -m unittest discover -s tests
python3 tools/build_cli.py
python3 -I asympta.pyz analyze examples/recursion.cpp
```

## 分析边界

- **只做静态上界推导**：采用数学整数模型，忽略机器整数溢出；分析结果可能偏松，遇到无法证明的情形会输出 `unknown`，不能当作精确运行时间使用。
- **不建模数组/容器内容**：凡是依赖数组元素值、图结构或复杂别名来决定复杂度的程序（如 Z 函数、DFS）超出当前建模范围。
- **预处理安全**：命令行会调用 Clang 处理预处理指令，请仅分析可信源码。更多边界细节见 [docs/architecture.md](docs/architecture.md)。
