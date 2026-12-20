import React, { useEffect, useRef, useState } from 'react'
import { createRoot } from 'react-dom/client'
import {
  BookOpen,
  ChevronDown,
  ChevronLeft,
  ChevronRight,
  CircleHelp,
  CodeXml,
  Copy,
  Check,
  Play,
  RotateCcw,
  Timer,
  X,
  FileCode2,
  Activity,
  ScanLine,
  Download,
  LoaderCircle,
  TriangleAlert,
  MousePointerClick,
  ChartNoAxesColumn,
  CircleCheck,
  FileUp,
} from 'lucide-react'
import { samples } from './samples'
import { compare, severity, Order, kinds, reasonText, editorColumn } from './result'
import Editor from './Editor'
import './style.css'

const initial = { source: samples[0][2], entry: 'solve', size: 'n' }
const shortcut = /Mac/.test(navigator.platform) ? '⌘ ↵' : 'Ctrl ↵'
const colors = ['#8492a6', '#7c90a4', '#0fa58c', '#7868ce', '#da8523']

function Overview({ data, rows, pick }) {
  const points = rows.flatMap((r) => r.points)
  const groups = new Map()
  for (const row of rows)
    for (const p of row.points) {
      if (!groups.has(p.expression)) groups.set(p.expression, { p, count: 0, line: row.line })
      groups.get(p.expression).count++
    }
  const parts = [...groups.values()].sort((a, b) => compare(a.p, b.p))
  const unknown = groups.get('unknown')?.count || 0
  return (
    <section className="overview">
      <h2>
        <ChartNoAxesColumn />
        分析概览
        <span className="timing">
          <Timer />
          {Math.round(data.stats.seconds * 1000)} ms
        </span>
      </h2>
      <div className="totals">
        {[
          ['执行点', points.length],
          ['已求界', points.length - unknown],
          ['未知', unknown],
        ].map(([label, num]) => (
          <div key={label}>
            <strong>{num}</strong>
            <span>{label}</span>
          </div>
        ))}
      </div>
      <div className="bar">
        {parts.map(({ p, count }) => (
          <i key={p.expression} style={{ background: colors[severity(p)], flex: count }} />
        ))}
      </div>
      <div className="legend">
        {parts.map(({ p, count, line }) => (
          <button
            key={p.expression}
            title="定位到首个对应执行点"
            onClick={() => pick(line, true, p)}
          >
            <i style={{ background: colors[severity(p)] }} />
            <Order p={p} size={data.size} />
            <b>{count}</b>
          </button>
        ))}
      </div>
      {!rows.length && <p>当前入口没有可展示的执行点。</p>}
    </section>
  )
}

function Details({ data, rows, selected, pick, source }) {
  const [stats, setStats] = useState(false)
  const index = rows.findIndex((r) => r.line === selected?.line)
  const line = rows[index]
  const step = (delta) => pick(rows[(index + delta + rows.length) % rows.length].line, true)
  const list = useRef()
  useEffect(() => {
    setStats(false)
  }, [selected])
  useEffect(() => {
    if (!stats && list.current) {
      const item = list.current.querySelector('.chosen')
      if (item && item.offsetTop + item.offsetHeight > list.current.clientHeight)
        list.current.scrollTop = item.offsetTop - 8
    }
  }, [selected, stats])
  return (
    <section className="details">
      <div className="tabs">
        <button className={!stats ? 'on' : ''} onClick={() => setStats(false)}>
          执行点详情
        </button>
        <button className={stats ? 'on' : ''} onClick={() => setStats(true)}>
          运行统计
        </button>
        {!stats && line && (
          <div className="right">
            <button className="icon" title="上一标注行" onClick={() => step(-1)}>
              <ChevronLeft />
            </button>
            <button className="icon" title="下一标注行" onClick={() => step(1)}>
              <ChevronRight />
            </button>
          </div>
        )}
      </div>
      {stats ? (
        <dl>
          {Object.entries(data.stats).map(([k, v]) => (
            <div key={k}>
              <dt>{k}</dt>
              <dd>{Array.isArray(v) ? v.join(', ') : String(v)}</dd>
            </div>
          ))}
        </dl>
      ) : line ? (
        <div className="inspect" ref={list} key={line.line}>
          <div className="snippet">
            <span>L{line.line}</span>
            <code>{source.split('\n')[line.line - 1]?.trim()}</code>
          </div>
          {line.points.map((p, i) => {
            const why = reasonText(p.reason)
            return (
              <button
                key={i}
                className={
                  'point ' + (selected.point === p && line.points.length > 1 ? 'chosen' : '')
                }
                onClick={() => pick(line.line, true, p)}
              >
                <div className="pointHead">
                  <ScanLine />
                  {kinds[p.kind] || p.kind}
                  <small>第 {editorColumn(source.split('\n')[line.line - 1], p.column)} 列</small>
                  <span className={'tag t' + severity(p)}>
                    <Order p={p} size={data.size} />
                  </span>
                </div>
                {why && <p>{why}</p>}
                {p.reason && <code className="reason">{p.reason}</code>}
              </button>
            )
          })}
        </div>
      ) : (
        <div className="empty">
          <MousePointerClick />
          选择带标注的代码行
        </div>
      )}
    </section>
  )
}

function App() {
  const [form, setForm] = useState(initial)
  const [sample, setSample] = useState(0)
  const [result, setResult] = useState(null)
  const [selected, setSelected] = useState(null)
  const [jump, setJump] = useState(null)
  const [error, setError] = useState('')
  const [busy, setBusy] = useState(false)
  const [copied, setCopied] = useState(false)
  const [file, setFile] = useState('')
  const help = useRef(),
    upload = useRef(),
    running = useRef(false)
  const rows = result?.lines.filter((l) => l.points.length) || []
  const modified =
    sample < 0 || form.source !== samples[sample][2] || form.entry !== 'solve' || form.size !== 'n'
  function clear() {
    setResult(null)
    setSelected(null)
    setError('')
  }
  function change(key, value) {
    if (form[key] === value) return
    clear()
    setForm((prev) => ({ ...prev, [key]: value }))
  }
  function pick(line, reveal, point) {
    const row = rows.find((l) => l.line === line)
    if (!row) return
    const target = point || row.points.reduce((a, b) => (compare(a, b) >= 0 ? a : b))
    setSelected({ line, point: target })
    if (reveal)
      setJump({
        lineNumber: line,
        column: editorColumn(form.source.split('\n')[line - 1], target.column),
      })
  }
  async function analyze(input = form) {
    if (running.current) return
    running.current = true
    setBusy(true)
    clear()
    try {
      const response = await fetch('/api/analyze', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json', 'X-Asympta': '1' },
        body: JSON.stringify(input),
      })
      const data = await response.json()
      if (!response.ok)
        throw new Error(
          typeof data.detail === 'string'
            ? data.detail
            : '请检查入口函数、规模参数和源码长度（最多 65,536 字符）',
        )
      const lines = input.source.split('\n')
      const valid = data.lines.filter((l) => l.points.length)
      const focus =
        valid.find((l) => l.points.some((p) => p.expression === 'unknown')) ||
        valid.find((l) => lines[l.line - 1]?.trim() === 'tick();') ||
        valid[0]
      setResult(data)
      if (focus) {
        const point = focus.points.reduce((a, b) => (compare(a, b) >= 0 ? a : b))
        setSelected({ line: focus.line, point })
        setJump({
          lineNumber: focus.line,
          column: editorColumn(lines[focus.line - 1], point.column),
        })
      }
    } catch (e) {
      setError(e.message)
    } finally {
      running.current = false
      setBusy(false)
    }
  }
  function load(i) {
    if (modified && !confirm('替换当前源码和入口设置？')) return
    const input = { ...initial, source: samples[i][2] }
    setForm(input)
    setSample(i)
    setFile('')
    analyze(input)
  }
  useEffect(() => {
    analyze(initial)
  }, [])
  async function importFile(e) {
    const f = e.target.files[0]
    e.target.value = ''
    if (!f || (modified && !confirm('替换当前源码？'))) return
    clear()
    if (f.size > 262144) return setError('文件过大，请选择较小的源码文件')
    let text
    try {
      text = await f.text()
    } catch {
      setError('无法读取文件')
      return
    }
    setForm((prev) => ({ ...prev, source: text.replace(/\r\n?/g, '\n') }))
    setSample(-1)
    setFile(f.name)
  }
  function download() {
    const url = URL.createObjectURL(
      new Blob([JSON.stringify(result, null, 2)], { type: 'application/json' }),
    )
    const a = document.createElement('a')
    a.href = url
    a.download = 'asympta.json'
    a.click()
    setTimeout(() => URL.revokeObjectURL(url), 1000)
  }
  async function copy() {
    try {
      await navigator.clipboard.writeText(form.source)
      setCopied(true)
      setTimeout(() => setCopied(false), 1500)
    } catch {
      alert('浏览器未允许复制，请在编辑器中全选后复制。')
    }
  }
  return (
    <>
      <header>
        <div className="wrap">
          <img src="/mark.svg" width="34" alt="" />
          <strong>Asympta</strong>
          <span className="title">复杂度分析工作台</span>
          <button className="help" onClick={() => help.current.showModal()}>
            <CircleHelp />
            使用说明
          </button>
        </div>
      </header>
      <main className="wrap">
        <div className="toolbar">
          <label className="sample">
            <BookOpen />
            <select
              aria-label="选择样例"
              value={sample}
              disabled={busy}
              onChange={(e) => load(+e.target.value)}
            >
              {sample < 0 && <option value="-1">自定义源码</option>}
              {samples.map(([name, note], i) => (
                <option value={i} key={name}>
                  {name} · {note}
                </option>
              ))}
            </select>
            <ChevronDown />
          </label>
          {['entry', 'size'].map((key, i) => (
            <label className="param" key={key}>
              {i ? '规模参数' : '入口函数'}
              <input
                disabled={busy}
                value={form[key]}
                maxLength={128}
                onChange={(e) => change(key, e.target.value)}
                onKeyDown={(e) => {
                  if (e.key === 'Enter') analyze()
                }}
              />
            </label>
          ))}
          <button
            className="reset"
            title="恢复当前样例"
            disabled={busy}
            onClick={() => load(Math.max(0, sample))}
          >
            <RotateCcw />
            重置
          </button>
          <button className="run" disabled={busy} onClick={() => analyze()}>
            {busy ? <LoaderCircle className="spin" /> : <Play fill="currentColor" />}
            {busy ? '分析中' : '开始分析'}
            <kbd>{shortcut}</kbd>
          </button>
        </div>
        <div className="workspace">
          <section className="source">
            <h2>
              <FileCode2 />
              <span className="filename">{file || 'solve.cpp'}</span>
              <span className="lang">C++17</span>
              <div className="right">
                <input
                  hidden
                  ref={upload}
                  type="file"
                  accept=".cpp,.cc,.cxx,.h,.hpp,.txt"
                  onChange={importFile}
                />
                <button
                  className="icon"
                  title="导入源码"
                  disabled={busy}
                  onClick={() => upload.current.click()}
                >
                  <FileUp />
                </button>
                <button className="icon" title="复制源码" onClick={copy}>
                  {copied ? <Check /> : <Copy />}
                </button>
              </div>
              <span className="boundTitle" title="同一行显示最宽上界，× 后为执行点个数">
                执行次数上界
              </span>
            </h2>
            <Editor
              source={form.source}
              size={form.size}
              onEdit={(s) => change('source', s)}
              rows={rows}
              selected={selected}
              onPick={pick}
              jump={jump}
              onRun={() => analyze()}
              locked={busy}
            />
            <footer>
              <CodeXml />
              {form.source.split('\n').length} 行<span>UTF-8</span>
              <span className="status">
                {result ? (
                  <>
                    <CircleCheck />
                    分析完成
                  </>
                ) : busy ? (
                  '正在分析'
                ) : error ? (
                  '分析中止'
                ) : (
                  '待分析'
                )}
              </span>
            </footer>
          </section>
          <aside>
            {result ? (
              <>
                <Overview data={result} rows={rows} pick={pick} />
                <Details
                  data={result}
                  rows={rows}
                  selected={selected}
                  pick={pick}
                  source={form.source}
                />
              </>
            ) : (
              <section className="empty">
                {busy ? (
                  <>
                    <LoaderCircle className="spin" />
                    正在推导执行次数上界…
                  </>
                ) : error ? (
                  <>
                    <TriangleAlert />
                    分析未完成<pre>{error}</pre>
                  </>
                ) : (
                  <>
                    <Activity />
                    源码或参数已修改<p>点击「开始分析」更新上界</p>
                  </>
                )}
              </section>
            )}
          </aside>
        </div>
        <div className="footnote">
          <span>单次入口调用 · 数学整数模型 · 同一行展示最宽上界，× 表示执行点数</span>
          <button disabled={!result} onClick={download}>
            <Download />
            导出 JSON
          </button>
        </div>
      </main>
      <dialog ref={help}>
        <h2>
          使用说明
          <button className="icon right" title="关闭" onClick={() => help.current.close()}>
            <X />
          </button>
        </h2>
        <p>
          选择样例，或输入和导入 C++17 子集源码。入口函数默认为 solve，规模参数默认为
          n。修改后点击开始分析，在编辑器中也可以按 {shortcut}。
        </p>
        <p>
          分析器静态推导一次入口调用中，每个执行点最坏累计执行次数的渐近上界。采用数学整数，不模拟机器溢出。仅分析你信任的源码。
        </p>
        <p>
          点击标注或代码行查看各执行点。×3
          表示同一行包含三个执行点，例如初始化、条件和步进。未知表示未能求界，0
          次表示不可达。点击概览中的阶可跳到对应位置。
        </p>
        <p>
          中文说明按分析器的理由摘要生成，灰框显示原始理由。详情列号按编辑器字符计算，导出 JSON
          保留原始 UTF-8 字节列号。样例和修改只保留在当前页面。
        </p>
      </dialog>
    </>
  )
}
createRoot(document.getElementById('root')).render(<App />)
