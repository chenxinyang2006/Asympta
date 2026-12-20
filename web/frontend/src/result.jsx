import React from 'react'

export const kinds = {
  decl: '变量声明',
  loop_init: '循环初始化',
  loop_cond: '循环条件',
  loop_step: '循环步进',
  if_cond: '分支条件',
  stmt: '语句',
  return: '返回语句',
  break: '跳出循环',
  continue: '继续循环',
  call: '函数调用',
}

export function severity(p) {
  if (p.expression === 'unknown') return 4
  if (p.expression === 'zero') return 0
  if (p.a === 0 && p.b === 0) return 1
  if (p.a < 1 || (p.a === 1 && p.b === 0)) return 2
  return 3
}

export function compare(a, b) {
  return severity(a) - severity(b) || a.a - b.a || a.b - b.b || 0
}

export function Order({ p, size }) {
  if (p.expression === 'unknown') return <>未知</>
  if (p.expression === 'zero') return <>0 次</>
  return (
    <>
      O(
      {p.expression.split(' ').map((term, i) => {
        const [base, power] = term.split('^')
        const exp = power?.replace(/[()]/g, '')
        return (
          <React.Fragment key={i}>
            {i > 0 && ' '}
            {base === 'n' ? size : base}
            {exp && <sup>{exp}</sup>}
            {base === 'log' && ' ' + size}
          </React.Fragment>
        )
      })}
      )
    </>
  )
}

export function reasonText(reason) {
  if (!reason) return '未提供额外说明'
  if (reason === 'single activation') return '入口只激活一次，此处的执行次数为常数阶。'
  if (reason === 'unresolved progress') return '缺少足够的进度或范围信息，无法确定有限上界。'
  const paid = reason.match(/^(?:individual hit count \/ )?positive charges paid by (.+)$/)
  if (paid)
    return `仅在费用为正时约束 ${paid[1]} 的范围。中间跳过的轮次也不会撤销进度，最后一笔费用单独计入。`
  if (reason.startsWith('sum paid by '))
    return '用 ' + reason.slice(12) + ' 的累计增长量限制总费用。'
  const power = reason.match(/^sum over hits with denominator power ([\d/]+)$/)
  if (power)
    return power[1] === '1'
      ? '按命中次序对费用求和。分母的一次幂对应调和级数，累加后引入对数因子。'
      : '按命中次序对费用求和，分母的增长指数为 ' + power[1] + '。'
  if (reason.includes('growth '))
    return (
      '用增长关系和可用跨度推导次数上界。' +
      (reason.endsWith('+ final test') ? '循环条件还包含末次检查。' : '')
    )
  return null
}

// Clang counts UTF-8 bytes. Monaco uses 1-based UTF-16 offsets.
export function editorColumn(line, bytes) {
  const encoder = new TextEncoder()
  let pos = 1,
    col = 1
  for (const ch of line) {
    if (pos >= bytes) break
    pos += encoder.encode(ch).length
    col += ch.length
  }
  return col
}
