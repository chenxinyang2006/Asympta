import harmonic from '../../../examples/harmonic.cpp?raw'
import growth from '../../../examples/growth.cpp?raw'
import affine from '../../../examples/affine.cpp?raw'
import amortized from '../../../examples/amortized.cpp?raw'
import recursion from '../../../examples/recursion.cpp?raw'
import parametric from '../../../examples/parametric.cpp?raw'
import unknown from '../../../examples/unknown.cpp?raw'

export const samples = [
  ['调和级数', '步长随外层循环增长', harmonic],
  ['增长图', '两级累加与平方根界', growth],
  ['仿射关系', '两个大项相消', affine],
  ['势能摊还', '动态数组倍增扩容', amortized],
  ['递归树', '二分递归与线性工作', recursion],
  ['参数化增长', '两级累加与外层求和', parametric],
  ['未知上界', '额外输入缺少规模约束', unknown],
]
