import React, { useEffect, useRef } from 'react'
import * as monaco from 'monaco-editor/esm/vs/editor/editor.api'
import 'monaco-editor/esm/vs/basic-languages/cpp/cpp.contribution'
import 'monaco-editor/esm/vs/editor/contrib/find/browser/findController'
import 'monaco-editor/esm/vs/editor/contrib/bracketMatching/browser/bracketMatching'
import Worker from 'monaco-editor/esm/vs/editor/editor.worker?worker'
import { compare, severity, Order, editorColumn } from './result'

self.MonacoEnvironment = { getWorker: () => new Worker() }
monaco.editor.defineTheme('scope', {
  base: 'vs',
  inherit: true,
  rules: [
    { token: 'keyword', foreground: '8741B3' },
    { token: 'number', foreground: 'B5521E' },
    { token: 'comment', foreground: '70827F' },
    { token: 'identifier', foreground: '193858' },
  ],
  colors: {
    'editorLineNumber.foreground': '#96a2af',
    'editorLineNumber.activeForeground': '#007664',
    'editor.selectionBackground': '#c6efe6',
    'editorIndentGuide.background1': '#e9eded',
  },
})

export default function Editor({
  source,
  onEdit,
  rows,
  selected,
  onPick,
  size,
  jump,
  onRun,
  locked,
}) {
  const host = useRef(),
    overlay = useRef(),
    instance = useRef(),
    highlight = useRef()
  const handlers = useRef()
  handlers.current = { onEdit, onPick, onRun }
  useEffect(() => {
    const ed = monaco.editor.create(host.current, {
      value: source,
      language: 'cpp',
      theme: 'scope',
      ariaLabel: 'C++ 源码',
      fontSize: 15,
      lineHeight: 29,
      fontFamily: '"SFMono-Regular", Consolas, "Liberation Mono", monospace',
      lineNumbersMinChars: 3,
      lineDecorationsWidth: 14,
      tabSize: 4,
      insertSpaces: true,
      automaticLayout: true,
      minimap: { enabled: false },
      folding: false,
      scrollBeyondLastLine: false,
      renderLineHighlight: 'none',
      padding: { top: 16, bottom: 16 },
      stickyScroll: { enabled: false },
      scrollbar: { verticalScrollbarSize: 8, horizontalScrollbarSize: 8 },
      unicodeHighlight: { ambiguousCharacters: false },
    })
    instance.current = ed
    highlight.current = ed.createDecorationsCollection()
    ed.onDidScrollChange((e) => {
      overlay.current.style.transform = 'translateY(' + -e.scrollTop + 'px)'
    })
    ed.onDidChangeModelContent(() => handlers.current.onEdit(ed.getValue()))
    ed.onMouseDown((e) => {
      if (e.target.position) handlers.current.onPick(e.target.position.lineNumber, false)
    })
    ed.addCommand(monaco.KeyMod.CtrlCmd | monaco.KeyCode.Enter, () => handlers.current.onRun())
    return () => {
      const model = ed.getModel()
      ed.dispose()
      model.dispose()
    }
  }, [])
  useEffect(() => {
    const ed = instance.current
    if (ed.getValue() !== source) {
      ed.setValue(source)
      ed.setScrollPosition({ scrollTop: 0, scrollLeft: 0 })
    }
  }, [source])
  useEffect(() => {
    instance.current.updateOptions({ readOnly: locked })
  }, [locked])
  useEffect(() => {
    const ed = instance.current
    const line = selected?.line
    if (!line) return highlight.current.clear()
    const marks = [
      {
        range: new monaco.Range(line, 1, line, 1),
        options: { isWholeLine: true, className: 'focusLine' },
      },
    ]
    if (selected.point) {
      const col = editorColumn(ed.getModel().getLineContent(line), selected.point.column)
      const word = ed.getModel().getWordAtPosition({ lineNumber: line, column: col })
      marks.push({
        range: new monaco.Range(line, col, line, word?.endColumn || col + 1),
        options: { inlineClassName: 'focusWord' },
      })
    }
    highlight.current.set(marks)
  }, [selected])
  useEffect(() => {
    if (jump) instance.current.revealPositionInCenterIfOutsideViewport(jump)
  }, [jump])
  return (
    <div className="editArea">
      <div ref={host} className="monacoBox" />
      <div
        className="bounds"
        onWheel={(e) => {
          const ed = instance.current
          ed.setScrollTop(ed.getScrollTop() + e.deltaY)
        }}
      >
        <div ref={overlay}>
          {rows.map(({ line, points }) => {
            const worst = points.reduce((a, b) => (compare(a, b) >= 0 ? a : b))
            return (
              <button
                key={line}
                style={{ top: 16 + (line - 1) * 29 }}
                className={selected?.line === line ? 'active' : ''}
                onClick={() => onPick(line, true)}
                title={'第 ' + line + ' 行 · ' + points.length + ' 个执行点 · ' + worst.expression}
              >
                <span className={'tag t' + severity(worst)}>
                  <Order p={worst} size={size} />
                </span>
                {points.length > 1 && <small>×{points.length}</small>}
              </button>
            )
          })}
        </div>
      </div>
    </div>
  )
}
