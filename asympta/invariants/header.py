"""Generate coordinates and prove facts at a loop or a call-chain header."""

from itertools import combinations
from math import gcd

from ..core.ir import SIZE, both, number
from ..core.smt import inductive
from .affine import infer


def terms(dim, scale=2):
    # Unitary differences & sums plus small scaled differences. No identifiers.
    for i in range(dim):
        yield ((i, 1),)
        yield ((i, -1),)
    for i, j in combinations(range(dim), 2):
        for s in (1, -1):
            for t in (1, -1):
                yield ((i, s), (j, t))
            for a in range(2, scale + 1):
                yield ((i, s * a), (j, -s))
                yield ((i, s), (j, -s * a))


def expr(f, values):
    parts = [values[i] if c == 1 else f"(* {number(c)} {values[i]})" for i, c in f]
    return parts[0] if len(parts) == 1 else "(+ " + " ".join(parts) + ")"


def show(f, names):
    if f == ():
        return "1"
    return "".join(
        ("+" if c > 0 else "-") + (str(abs(c)) + "*" if abs(c) != 1 else "") + names[i]
        for i, c in f
    ).lstrip("+")


def choose_refs(c, r):
    # Removing a template only loses precision. SMT still sees the full transition.
    live = c.control
    changed = [k for k in r.pre if r.post[k] != r.pre[k]]
    varied = [k for k in changed if r.pre[k] in live]
    stable = [
        k
        for k in r.pre
        if k != SIZE and k not in changed and r.pre[k] in live and r.initial[k] != 'n'
    ]
    return [SIZE] + varied + stable


def normalized(keys, coefficients):
    """Canonical sparse integer coordinate in storage identities."""
    scale = gcd(*coefficients)
    if not scale:
        return ()
    if next(x for x in coefficients if x) < 0:
        scale = -scale
    return tuple((k, a // scale) for k, a in zip(keys, coefficients) if a)


class Coordinates:
    def __init__(self, c, r):
        self.r = r
        self.refs = refs = choose_refs(c, r)
        self.names = [c.names[x] for x in refs]
        self.forms = list(terms(len(refs)))
        self.projected = set()
        # Keep the full invariant vocabulary. The growth graph only needs
        # coordinates that can reach a control or a nested activation.
        roots = list(r.controls()) + [e.enabled for e in r.events]
        # A product or quotient used in a later loop can be charged here
        # even when its factors do not affect this loop's control flow.
        roots.extend(v for v, *_ in r.arithmetic if v in c.control)
        pending = list(r.children)
        while pending:
            child = pending.pop()
            roots.extend(child.controls())
            roots.extend(e.enabled for e in child.events)
            pending.extend(child.children)
        self.focus = c.dependencies_of(roots)
        active = {0} | {i for i, k in enumerate(refs) if r.pre[k] in self.focus}
        self.progress = [f for f in self.forms if all(i in active for i, _ in f)]

        def expressions(env):
            values = [env[x] for x in refs]
            return {f: expr(f, values) for f in self.forms}

        self.init = expressions(r.initial)
        self.x = expressions(r.pre)
        self.y = expressions(r.post)
        self.inc = {f: f"(- {self.y[f]} {self.x[f]})" for f in self.forms}

    def extend(self, coordinate, names):
        """A projected direction is a candidate. It needs the same proofs as a scalar."""
        if not any(self.r.pre[k] in self.focus for k, _ in coordinate):
            return []
        if coordinate in self.projected:
            return []
        self.projected.add(coordinate)
        r = self.r
        first = expr(coordinate, r.initial)
        x, y = expr(coordinate, r.pre), expr(coordinate, r.post)
        j = len(self.names)
        self.names.append('(' + show(coordinate, names) + '-entry)')
        added = []
        for sign in (1, -1):
            f = ((j, sign),)

            def centered(value, sign=sign):
                return f"(- {value} {first})" if sign == 1 else f"(- {first} {value})"

            self.progress.append(f)
            self.init[f], self.x[f], self.y[f] = '0', centered(x), centered(y)
            self.inc[f] = f"(- {self.y[f]} {self.x[f]})"
            added.append(f)
        return added

    def label(self, f):
        return show(f, self.names)


def header(z, r, domain, context):
    """Initiation and simultaneous preservation are mandatory, including skipped paths."""
    base = (*context, *r.facts)
    refs = domain.refs
    eq = infer(z, r, refs, base) if sum(r.post[k] != r.pre[k] for k in refs) >= 2 else []
    constants = {0, 1, -1}
    for v in r.literals:
        constants.update((v, -v, 1 - v, v - 1))
    varying = [f for f in domain.forms if domain.x[f] != domain.y[f]]

    def candidates(values):
        out = {
            (f, k): f"(>= {values[f]} {number(k)})"
            for f in varying
            for k in (sorted(constants) if len(f) == 1 else (1, 0, -1))
        }
        out.update(
            {(f, None): f"(>= {values[f]} {domain.init[f]})" for f in varying if len(f) == 1}
        )
        return out

    step = both(r.guard, r.back)
    facts = inductive(
        z,
        (*base, *eq),
        candidates(domain.init),
        candidates(domain.x),
        [(step, candidates(domain.y))],
    )
    # Discard weaker literals, retaining symbolic comparisons to the entry.
    strongest = {}
    for f, k in facts:
        if k is not None:
            strongest[f] = max(k, strongest.get(f, k))
    return (*base, *eq, *(v for (f, k), v in facts.items() if k is None or strongest[f] == k))
