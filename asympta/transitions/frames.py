"""Inductive summaries over finite call trees, with one count per direct guard.

The only input to the induction is a single frame's symbolic transition. Every
enabled child contributes its own return and vector of subtree counts. Costs
inside child loops are composed separately by the region engine.
"""

from ..bounds.orders import ZERO
from ..bounds.size import Sizes
from ..core.ir import COMPARISON, FALSE, TRUE, ite, number, positive_part
from ..core.smt import conjunction, keep
from ..invariants.affine import hull


def feature_map(r, circuit):
    """Piecewise-affine coordinates split at comparisons of arguments.

    One orientation suffices since (a-b)^+ - (b-a)^+ = a-b.
    """
    formals = set(r.pre.values())
    cuts = {(x, "0") for x in formals}
    for ref in circuit.references(e.enabled for e in r.events):
        for _, a, b in COMPARISON.findall(circuit.defs[ref] or ""):
            if b in formals:
                a, b = b, a
            if a in formals and (b in formals or b.isdecimal()):
                cuts.add((a, b))

    def features(state):
        values = {v: state[k] for k, v in r.pre.items()}
        return [
            *values.values(),
            *(positive_part(f"(- {values[a]} {values.get(b, b)})") for a, b in sorted(cuts)),
        ]

    return features


def projection(rows, args, index):
    """Solve for a single output. Never export a restriction on the inputs."""
    for row in rows:
        if abs(row[index]) != 1 or any(row[len(args) + 1 : index]) or any(row[index + 1 :]):
            continue
        terms = [f"(* {number(-row[index] * a)} {v})" for a, v in zip(row, ["1", *args]) if a]
        return "(+ 0 " + " ".join(terms) + ")" if terms else "0"
    return None


def induct(z, r, features, returned, guards):
    # Empty span initially admits no enabled child, hence just the leaves.
    # Each separating model expands the span until it is closed under a frame.
    args = features(r.pre)
    coords = [*args, *([r.return_expr] if returned else [])]
    offset = len(coords)
    children = []
    for i, edge in enumerate(r.edges):
        costs = [f"cost{i}x{j}" for j in range(len(guards))]
        z.send("\n".join(f"(declare-const {name} Int)" for name in costs))
        child = features(edge.args)
        if returned:
            child.append(edge.result)
        children.append((edge.enabled, [*child, *costs]))
    for j, guard in enumerate(guards):
        contributions = [ite(guard, "1", "0")]
        contributions.extend(ite(hit, vs[offset + j], "0") for hit, vs in children)
        coords.append("(+ " + " ".join(contributions) + ")")

    rows = hull(z, (), coords, children=children)
    if not rows:
        return [], {}
    actual = features(r.initial)
    if returned:
        actual.append(r.call_result)
    counts = {}
    for j, guard in enumerate(guards):
        value = projection(rows, actual, offset + 1 + j)
        if value is not None:
            counts[guard] = value
    return rows, counts


def returns(z, r, features, rows):
    """An exact result can be substituted at a call site. Otherwise retain
    independently inductive inequalities only in the corresponding scope.
    """

    def result(state):
        values = features(state)
        return projection(rows, values, len(values) + 1)

    value = result(r.initial)
    if value is not None:
        edges = [f"(=> {e.enabled} (= {e.result} {result(e.args)}))" for e in r.edges]
        return edges, f"(= {r.call_result} {value})", True

    def bounds(state, ret):
        return {
            (op, i): f"({op} {ret} {x})"
            for i, x in enumerate(["0", *features(state)])
            for op in ("<=", ">=")
        }

    candidates = bounds(r.pre, r.return_expr)
    children = [(e.enabled, bounds(e.args, e.result)) for e in r.edges]
    while candidates:
        hypotheses = [f"(=> {g} {conjunction(*(b[k] for k in candidates))})" for g, b in children]
        valid = keep(z, hypotheses, candidates)
        if len(valid) == len(candidates):
            actual = bounds(r.initial, r.call_result)
            return hypotheses, conjunction(*(actual[k] for k in valid)), False
        candidates = valid
    return [], None, False


def summarize_call(z, r, c, live, stats):
    if not r.edges or any(e.loops for e in r.edges):
        return
    returned = bool(
        r.return_expr and (r.call_result in live or any(e.result in live for e in r.edges))
    )
    guards = sorted(
        {TRUE, *(ev.enabled for ev in r.events), *(q.enter for q in r.children)} - {FALSE}
    )
    features = feature_map(r, c)
    rows, counts = induct(z, r, features, returned, guards)
    r.contract.counts = counts
    stats["call_counts"] += len(counts)
    if returned:
        facts, post, exact = returns(z, r, features, rows)
        if not post:
            return
        if exact:
            # A total expression is defined on all inputs. Inexact contracts
            # can have an empty fiber. Keep them out of the descent proof.
            r.facts.extend(facts)
            r.contract.general.append(post)
        else:
            r.contract.returns = (facts, post)
        stats["return_summaries"] += 1


def tighten_visits(z, r, context, unit, visits, circuit):
    """Consume identities about finite trees only after a finite bound is proved."""
    if not r.contract.counts:
        return
    counts = r.contract.counts
    sizes = Sizes(circuit, z, unit, context, counts.values())
    empty = keep(z, context, {g: f"(= {v} 0)" for g, v in counts.items()})
    bounds = sizes.ranges((), counts)
    for g in empty:
        bounds[g] = ZERO
    for g, cost in bounds.items():
        if unit.better(cost, visits.get(g, visits[TRUE])[0]):
            visits[g] = cost, "inductive subtree count"
