"""Affine equalities at a loop head, using exact rows and symbolic countermodels.

Rows describe *abstract models* of integer formulas. No program executions,
observed counts, or expected growth labels are used. An equality is retained
only when both initiation and consecution are proved.
"""

import re
from fractions import Fraction
from math import lcm

from ..core.ir import both, number
from ..core.smt import Inconclusive, conjunction


def normals(rows, dim):
    # Nullspace of homogeneous row vectors [1, x1, ...]. Rational RREF.
    pivots = {}
    for row in rows:
        v = list(map(Fraction, row))
        for i, u in pivots.items():
            if v[i]:
                v = [x - v[i] * y for x, y in zip(v, u)]
        col = next((i for i, x in enumerate(v) if x), None)
        if col is None:
            raise Inconclusive("dependent separating model")
        v = [x / v[col] for x in v]
        for i, u in pivots.items():
            pivots[i] = [x - u[col] * y for x, y in zip(u, v)]
        pivots[col] = v
    for j in range(dim):
        if j in pivots:
            continue
        normal = [Fraction(i == j) for i in range(dim)]
        for i, u in pivots.items():
            normal[i] = -u[j]
        scale = lcm(*(x.denominator for x in normal))
        yield tuple(int(x * scale) for x in normal)


def constraints(orth, coords, *, constant="1"):
    return [
        "(= 0 (+ 0 "
        + " ".join(f"(* {number(c)} {x})" for c, x in zip(v, [constant, *coords]) if c)
        + "))"
        for v in orth
    ]


def countermodel(z, assumptions, coords, orth):
    if not orth:
        return None
    ids = [f"hull{i}" for i in range(len(coords))]
    defs = [f"(define-fun {key} () Int {x})" for key, x in zip(ids, coords)]
    fail = "(not (and " + " ".join(constraints(orth, ids)) + "))"
    test = "(assert (and " + " ".join([*assumptions, fail]) + "))"
    with z.query(defs, test) as verdict:
        if verdict == "unsat":
            return None
        if verdict == "unknown":
            # No separator and no proof. Abandon this optional set of
            # equations while retaining independent progress proofs.
            z.circuit.affine_unknown += 1
            return []
        if verdict != "sat":
            raise Inconclusive("affine hull query failed")
        model = z.send("(get-value (" + " ".join(ids) + "))")
        got = {
            name: int(n) if n else -int(neg)
            for name, n, neg in re.findall(r"\((hull\d+)\s+(?:(\d+)|\(-\s+(\d+)\))\)", model)
        }
        if got.keys() != set(ids):
            raise Inconclusive("missing affine hull coordinate")
        return [1, *(got[x] for x in ids)]


def hull(z, context, vector, *, children=(), seeds=()):
    """Smallest inductive affine hull of a relation in these coordinates.

    With no children this is the affine hull of a single step. One predecessor
    describes a loop, multiple children describe a call tree. The empty span
    initially admits no predecessor. Each new witness increases the rank.
    """
    rows = []
    pending = list(reversed(seeds))
    while True:
        orth = list(normals(rows, len(vector) + 1))
        if not orth:
            return []
        # Once a seed is contained it stays contained as the span grows.
        row = None
        while pending:
            assumptions, coords = pending[-1]
            row = countermodel(z, assumptions, coords, orth)
            if row is not None:
                break
            pending.pop()
        if row is None:
            assumptions = [f"(=> {g} {conjunction(*constraints(orth, v))})" for g, v in children]
            row = countermodel(z, (*context, *assumptions), vector, orth)
        if row is None:
            return orth if rows else []
        if not row:
            return []
        rows.append(row)


def infer(z, r, refs, base):
    init, pre, post = ([env[x] for x in refs] for env in (r.initial, r.pre, r.post))
    # Start with the entry and its one-step image. This avoids asking SMT
    # to satisfy large provisional Diophantine equations before a basis is
    # available. Closure still has to hold over every possible predecessor.
    step = (*base, both(r.guard, r.back))
    first = (*step, *(f"(= {x} {y})" for x, y in zip(pre, init) if x != y))
    rows = hull(z, step, post, children=[("true", pre)], seeds=[(base, init), (first, post)])
    return constraints(rows, pre)
