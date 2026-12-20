# Asympta 本地分析工作台

本目录独立于分析器。React 和 Monaco Editor 的静态资源由 FastAPI 同源提供。分析请求由独立进程调用上一级目录的 `asympta.pyz`。整个目录可单独移除，更新兼容的分析器包后无需重新编译前端。

## 启动

服务使用 Linux 合并的 `/usr` 布局，需要 `/usr/bin/python3` 3.10+、`/usr/bin/clang++`、libz3、prlimit、Bubblewrap 和可用的用户命名空间。前端构建使用 Node.js 24 和 npm。命令从项目根目录执行。

```bash
python3 tools/build_cli.py
cd web
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
(cd frontend && npm ci && npm run build)
.venv/bin/python server.py
```

打开 http://127.0.0.1:8765/ 。可通过环境变量 `PORT` 修改端口。远程开发时将该端口转发至本机。后续启动只需在 `web/` 运行最后一条命令。分析器源码变化后重新生成根目录的 `asympta.pyz`，网页或 [C++ 示例](../examples/)变化后在 `web/frontend/` 重新执行 `npm run build`。

## 使用

1. 选择内置样例会自动分析，也可在编辑器右上角导入本机 UTF-8 源码。修改内容只在页面内保留，刷新会重置。
2. 设置入口函数和规模参数，点击「开始分析」或在编辑器内按 Ctrl+Enter（macOS 为 ⌘+Enter）。编辑后清空过期结果。
3. 同行选择最宽的阶，存在未知时显示未知。× 后为该行执行点数量。点代码或标注看各点的原始理由，点图例跳到相应阶的首个执行点。统计和 JSON 对应本次实际运行。

页面给出单次入口调用的累计次数上界。中文提示仅解释部分已知理由，原始理由保留。列号从 UTF-8 字节位置换算为编辑器的 UTF-16 位置。未提供完整证明树、增长图或迭代回放。

## 接口与边界

`POST /api/analyze` 需要 `Content-Type: application/json` 和 `X-Asympta: 1`。请求示例如下。

```json
{"source":"void solve(int n){for(int i=0;i<n;++i){}}","entry":"solve","size":"n"}
```

成功返回 CLI 的原始 JSON 对象。当前限制为 65,536 个源码字符、400,000 字节请求体、同时两个进程、每次分析预算 30 秒、外层超时 40 秒。编译诊断由接口以 422 返回。只读取包和系统工具链，隔离网络及工作区，使用独立临时目录。隔离启动失败时不会退回直接运行。

仅适用于本机个人使用。服务没有用户认证，不要公开转发或用来处理不可信输入。不会执行提交的 C++ 程序，Clang 仍会处理预处理指令和头文件。

## 验证

在服务运行期间，从 `web/` 目录执行以下命令。浏览器测试可通过 CHROMIUM 指定已有的 Chromium 可执行文件，此时可以跳过浏览器安装。

```bash
.venv/bin/python test_api.py
.venv/bin/python -m pip install playwright
.venv/bin/playwright install chromium
.venv/bin/python smoke_ui.py
```
