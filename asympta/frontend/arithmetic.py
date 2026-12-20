"""Arithmetic over evaluated operands. Keep the SMT fragment linear."""

from ..core.ir import FALSE, TRUE, ite, number

COMPARISONS = {'==': '=', '!=': 'distinct', '>=': '>=', '<=': '<=', '>': '>', '<': '<'}


def truth(value):
    return (TRUE if int(value) else FALSE) if value.isdecimal() else f"(distinct {value} 0)"


def linear(op, a, k):
    """C++ truncates integer division toward zero, including negative dividends."""
    if op == '*':
        return f"(* {a} {number(k)})"
    if op in ('/', '%') and k:
        q = f"(ite (>= {a} 0) (div {a} {abs(k)}) (- (div (- {a}) {abs(k)})))"
        if k < 0:
            q = f"(- {q})"
        return q if op == '/' else f"(- {a} (* {number(k)} {q}))"
    if op in ('<<', '>>') and 0 <= k < 128:
        return f"(* {a} {1 << k})" if op == '<<' else f"(div {a} {1 << k})"


def binary(flow, op, a, b):
    c, r = flow.c, flow.r
    left, right = c.integer(a), c.integer(b)
    if op in ('+', '-', '*') and left is not None and right is not None:
        value = {'+': left + right, '-': left - right, '*': left * right}[op]
        if value.bit_length() <= 512:
            return number(value)
    if op in ('+', '-'):
        return f"({op} {a} {b})"
    if op in COMPARISONS:
        return ite(f"({COMPARISONS[op]} {a} {b})", '1', '0')
    if op == '*' and left is not None:
        return linear(op, b, left)
    if right is not None and (value := linear(op, a, right)):
        return value
    if op == '*':
        v = c.product(a, b)
    elif op == '/':
        v = c.quotient(a, b)
    elif op == '%':
        v = c.fresh()
        c.dependencies[v] = (a, b)
        c.smt.append(f"(assert (=> (and (>= {a} 0) (> {b} 0)) (and (>= {v} 0) (< {v} {b}))))")
    elif op in ('<<', '>>'):
        v = c.fresh()
        c.dependencies[v] = (a, b)
    else:
        return flow.opaque('uninterpreted arithmetic')
    r.arithmetic.append((v, op, a, b))
    return v


def resolve_constants(model):
    """Only an unchanged loop cell can inherit a constant from the entry.

    Add the equalities locally, after seeing every write including nested effects.
    Recursive parameters can change between frames, even without a local write.
    """
    c = model.c
    for r in [model.root, *model.regions]:
        if r.kind == 'loop':
            for k, v in r.pre.items():
                if r.post[k] == v and (a := c.integer(r.initial[k])) is not None:
                    c.constants[v] = a
        for v, op, x, y in r.arithmetic:
            if op == '*' and c.integer(x) is not None:
                x, y = y, x
            k = c.integer(y)
            if k is not None and (expr := linear(op, x, k)):
                r.facts.append(f"(= {v} {expr})")
            elif op in ('<<', '>>'):
                r.losses.add('variable shift')
