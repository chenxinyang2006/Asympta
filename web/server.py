"""Loopback-only adapter for the standalone Asympta command."""
import asyncio
import json
import os
from pathlib import Path
import signal

from fastapi import FastAPI, HTTPException, Request, Response
from fastapi.staticfiles import StaticFiles
from pydantic import BaseModel, Field
from starlette.middleware.trustedhost import TrustedHostMiddleware
import uvicorn

ROOT = Path(__file__).resolve().parent
CLI = ROOT.parent / 'asympta.pyz'
app = FastAPI(docs_url=None, redoc_url=None, openapi_url=None)
app.add_middleware(TrustedHostMiddleware, allowed_hosts=['localhost', '127.0.0.1'])
slots = asyncio.Semaphore(2)


class Analysis(BaseModel):
    source: str = Field(min_length=1, max_length=65536)
    entry: str = Field(default='solve', pattern=r'^[A-Za-z_]\w*$', max_length=128)
    size: str = Field(default='n', pattern=r'^[A-Za-z_]\w*$', max_length=128)


@app.middleware('http')
async def local_ui(request: Request, call_next):
    if request.method == 'POST':
        # A foreign page cannot send this header without a CORS preflight.
        if request.headers.get('x-asympta') != '1':
            return Response(status_code=403)
        length = request.headers.get('content-length', '')
        if not length.isdecimal() or len(length) > 6 or int(length) > 400000:
            return Response(status_code=413)
    response = await call_next(request)
    response.headers['X-Frame-Options'] = 'DENY'
    response.headers['X-Content-Type-Options'] = 'nosniff'
    return response


@app.post('/api/analyze')
async def analyze(data: Analysis):
    if not data.source.strip():
        raise HTTPException(422, '请输入 C++ 源码')
    if not CLI.is_file():
        raise HTTPException(503, '找不到 asympta.pyz')
    # Expose the system toolchain and this single package, never the workspace.
    cmd = [
        'prlimit', '--as=1610612736', '--cpu=35', '--core=0', '--',
        'bwrap', '--unshare-all', '--die-with-parent', '--ro-bind', '/usr', '/usr',
        '--symlink', 'usr/lib', '/lib', '--symlink', 'usr/lib64', '/lib64',
        '--symlink', 'usr/bin', '/bin', '--dev', '/dev', '--tmpfs', '/tmp',
        '--ro-bind', str(CLI), '/app.pyz', '--clearenv', '--setenv', 'PATH', '/usr/bin',
        '--setenv', 'LANG', 'C.UTF-8', '/usr/bin/python3', '-I', '/app.pyz',
        'analyze', '--entry', data.entry, '--size', data.size, '--seconds', '30', '--json', '-',
    ]
    if slots.locked():
        raise HTTPException(429, '分析器正在处理其他请求，请稍后重试')
    async with slots:
        try:
            proc = await asyncio.create_subprocess_exec(
                *cmd, stdin=asyncio.subprocess.PIPE, stdout=asyncio.subprocess.PIPE,
                stderr=asyncio.subprocess.PIPE, start_new_session=True,
            )
        except OSError as e:
            raise HTTPException(503, '启动失败，请检查 prlimit 和 bwrap') from e
        try:
            out, err = await asyncio.wait_for(proc.communicate(data.source.encode()), 40)
        except asyncio.TimeoutError as e:
            raise HTTPException(504, '分析超时，请缩小输入规模') from e
        finally:
            if proc.returncode is None:
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                await proc.wait()
    if proc.returncode:
        message = err.decode(errors='replace').split('asympta.pyz: error: ')[-1]
        message = message.split('app.pyz: error: ')[-1].strip()
        raise HTTPException(422 if proc.returncode == 2 else 502,
                            message[:2000] or '分析中止，请检查系统依赖或简化源码')
    try:
        return json.loads(out)
    except ValueError as e:
        raise HTTPException(502, '分析器未返回有效 JSON') from e


app.mount('/', StaticFiles(directory=ROOT / 'frontend/dist', html=True, check_dir=False))

if __name__ == '__main__':
    uvicorn.run(app, host='127.0.0.1', port=int(os.getenv('PORT', '8765')))
