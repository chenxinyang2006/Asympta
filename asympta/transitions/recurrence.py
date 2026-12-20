"""Bound the total work of guarded call trees. Counts are per activation."""

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import permutations

from ..bounds.orders import ONE, ZERO, N, Order, Scope, polynomial, product, substitute, terms
from ..bounds.size import Sizes
from ..core.ir import FALSE, SIZE, TRUE, Region, either, ite, neg, number, positive_part
from ..core.smt import inductive, keep


@lru_cache(maxsize=128)
def exponent(arity, divisor):
    """Exact for commensurate integer powers. Otherwise round upward on a grid."""
    # For log_b(a)=p/q in lowest terms, b is a perfect q-th power.
    for q in [*range(1, divisor.bit_length() + 1), 256]:
        target = arity**q
        low, high = -1, target.bit_length()
        while high - low > 1:
            mid = (low + high) // 2
            if divisor**mid >= target:
                high = mid
            else:
                low = mid
        if divisor**high == target or q == 256:
            return Fraction(high, q)


@dataclass
class Tree:
    arity: int
    divisor: int
    unit: Scope
    context: tuple
    leaf: str
    partition: bool = False
    contracts: bool = False
    loses_mass: bool = False
    identity: bool = False
    frames: Order = None

    def subtree(self, work, leaf_only=False):
        """At any reachable frame, sum the local factors in that frame's scale."""
        if work in (None, ZERO) or self.arity == 0:
            return work
        if self.identity:
            return work if leaf_only and self.arity == 1 else product(self.frames, work)
        return polynomial((self.sum_local(i, leaf_only), c) for i, c in terms(work))

    def to_caller(self, work):
        return work if self.identity else substitute(work, self.unit.size)

    def compose(self, work, leaf_only=False):
        return self.to_caller(self.subtree(work, leaf_only))

    def accumulate(self, local, visits):
        """Compare the whole tree with the number of visits times peak work."""
        peak = product(visits, self.to_caller(local))
        summed = self.compose(local)
        return peak if self.caller.better(peak, summed) else summed

    @property
    def caller(self):
        return self.unit if self.identity else self.unit.outer

    def sum_local(self, work, leaf_only=False):
        if work in (None, ZERO) or self.arity == 0:
            return work
        if leaf_only and self.arity == 1:
            return work
        if self.loses_mass and work[0] >= 1:
            return work
        if self.divisor == 1:
            if self.arity == 1 and self.contracts:
                return work if work[0] > 0 else (0, work[1] + 1)
            if self.partition:
                if work == (0, 0):
                    return N
                if self.contracts:
                    if work[0] < 1:
                        return N
                    if work[0] == 1:
                        return 1, work[1] + 1
                    return work
            return product(work, N)
        # Compare against a certified upper exponent. Repeated root extraction
        # may give work an enormous denominator. Never exponentiate by it.
        e = exponent(self.arity, self.divisor)
        if work[0] < e:
            return e, 0
        if work[0] == e and self.divisor**e.numerator == self.arity**e.denominator:
            return e, work[1] + 1
        return work

    def reason(self):
        if self.divisor > 1:
            return f"at most {self.arity} children, divisor {self.divisor}" + (
                ", total size contracts" if self.loses_mass else ""
            )
        return ("partition potential" if self.partition else "single-branch descent") + (
            ", contracting" if self.contracts else ""
        )

    def visits(self, z, r):
        """Frame counts for one enabled operation, including the last frame."""
        guards = {TRUE, *(e.enabled for e in r.events), *(child.enter for child in r.children)}
        guards = sorted(guards)
        absent = keep(z, self.context, {g: neg(g) for g in guards if g != TRUE})
        leaves = {}
        if self.arity == 1:
            leaves = keep(
                z, self.context, {g: f"(=> {g} {self.leaf})" for g in guards if g not in absent}
            )
        return {
            g: (ZERO, "infeasible event")
            if g in absent
            else (
                self.compose(ONE, g in leaves),
                self.reason() + (" / leaf only" if g in leaves else ""),
            )
            for g in guards
        }


def chain_view(z, r, context, tree):
    """One activation is one body visit. Multiple call sites must be exclusive."""
    if not r.edges or any(e.loops for e in r.edges):
        return None
    if tree is not None:
        if tree.arity != 1:
            return None
    elif len(r.edges) > 1:
        count = "(+ " + " ".join(ite(e.enabled, "1", "0") for e in r.edges) + ")"
        if z.refuted(context, [f"(<= {count} 1)"]):
            return None
    back = FALSE
    for edge in r.edges:
        back = either(back, edge.enabled)
    # Preserve the original region, return frames and sibling multiplicities.
    view = Region(
        "rec",
        r.enter,
        events=r.events,
        parent=r.parent,
        initial={**r.initial, SIZE: "n"},
        pre={**r.pre, SIZE: "n"},
        post={**r.pre, SIZE: "n"},
        back=back,
        next_body=back,
        literals=r.literals,
        arithmetic=r.arithmetic,
        facts=r.facts.copy(),
        children=r.children,
    )
    for k, x in r.pre.items():
        # There is no successor to constrain on the terminal frame.
        view.post[k] = r.edges[-1].args[k]
        for edge in reversed(r.edges[:-1]):
            view.post[k] = ite(edge.enabled, edge.args[k], view.post[k])
        if view.post[k] == x:
            view.facts.append(f"(= {x} {r.initial[k]})")
    return view


def edge_guard(edge):
    if not edge.loops:
        return edge.enabled
    terms = [fact for q in edge.loops for fact in [q.enter, *q.facts, q.guard]]
    return "(and " + " ".join([*terms, edge.enabled]) + ")"


def repetitions(z, loop, context):
    """Constant bound for a loop around a call. Search by displacement from entry."""
    changed = [k for k in loop.pre if loop.pre[k] != loop.post[k]]
    step = (*context, loop.enter, *loop.facts, loop.guard)

    def delta(a, b, sign):
        return f"(- {a} {b})" if sign == 1 else f"(- {b} {a})"

    forms = keep(
        z,
        (*step, loop.back),
        {(k, s): f"(>= {delta(loop.post[k], loop.pre[k], s)} 1)" for k in changed for s in (-1, 1)},
    )
    if not forms:
        return None

    def at_most(t):
        return bool(
            keep(
                z,
                step,
                {(k, s): f"(< {delta(loop.pre[k], loop.initial[k], s)} {t})" for k, s in forms},
            )
        )

    if not at_most(64):
        return None
    lo, hi = 0, 64
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if at_most(mid):
            hi = mid
        else:
            lo = mid
    return hi


def branching(z, r, context):
    """Bound siblings jointly, preserving mutually exclusive alternatives."""
    counts = {}
    ceiling = 0
    guards = []
    for edge in r.edges:
        if len(edge.loops) == 1:
            loop = edge.loops[0]
            hits = loop.contract.counts.get(edge.enabled)
            if hits is not None:
                # Counts for distinct sites can share a guard. Each site still
                # contributes separately. Use the same finite search as below.
                term = ite(loop.enter, hits, "0")
                if not z.refuted(context, [f"(<= {term} 64)"]):
                    guards.append(term)
                    ceiling += 64
                    continue
        bound = 1
        ctx = context
        for loop in edge.loops:
            if loop not in counts:
                counts[loop] = repetitions(z, loop, ctx)
            if counts[loop] is None:
                return None
            bound *= counts[loop]
            ctx = (*ctx, loop.enter, *loop.facts, loop.guard)
        # A local branch may change across iterations. Only the outer loop
        # activation, fixed in this frame, can guard the full multiplicity.
        test = edge.loops[0].enter if edge.loops else edge.enabled
        guards.append(ite(test, str(bound), "0"))
        ceiling += bound
    children = "(+ 0 " + " ".join(guards) + ")"
    low = -1
    while ceiling - low > 1:
        mid = (low + ceiling) // 2
        if not z.refuted(context, [f"(<= {children} {mid})"]):
            ceiling = mid
        else:
            low = mid
    return ceiling, f"(= {children} 0)"


def solve_tree(z, r, context, unit, circuit):
    """Induct over calls, then check a decreasing argument or interval width."""
    if not r.edges:
        return context, Tree(0, 1, unit, context, 'true', identity=True)
    refs = list(r.pre)
    forms = [(i, None) for i in refs] + list(permutations(refs, 2))

    def value(form, d):
        i, j = form
        return d[i] if not j else f"(- {d[i]} {d[j]})"

    start = {k: value(k, r.initial) for k in forms}
    head = {k: value(k, r.pre) for k in forms}
    edges = [(edge_guard(e), {k: value(k, e.args) for k in forms}) for e in r.edges]

    def every(k, inequality):
        # Each candidate uses one coordinate, at the parent and the child.
        return (
            "(and "
            + " ".join(
                f"(=> {guard} {inequality.format(child=args[k], parent=head[k])})"
                for guard, args in edges
            )
            + ")"
        )

    def check(k, c, d):
        if c is None:
            return f"(<= {d[k]} (* 1024 {unit}))"
        if c == "start":
            return f"(<= {d[k]} {start[k]})"
        return f"(>= {d[k]} {number(c)})"

    # Use simultaneous induction here as well. In particular an equality
    # base case may require a positive or nonnegative parameter invariant.
    def candidates(state):
        return {(k, c): check(k, c, state) for k in forms for c in (None, "start", 1, 0, -1024)}

    facts = inductive(
        z,
        context,
        candidates(start),
        candidates(head),
        [(guard, candidates(args)) for guard, args in edges],
    )
    valid = (*context, *facts.values())
    sizes = Sizes(circuit, z, unit, context, start.values())
    roots = sizes.ranges((), {k: positive_part(start[k]) for k in forms if (k, -1024) in facts})
    downs = keep(z, valid, {k: every(k, "(< {child} {parent})") for k in roots})
    if not downs:
        return valid, None
    siblings = branching(z, r, valid)
    if not siblings:
        return valid, None
    arity, leaf = siblings
    choices = sorted({2, 3, 4, *[c for c in [*r.literals, arity] if 2 <= c <= 64]})
    answer = None
    for k in sorted(downs, key=lambda form: unit.key(roots[form])):
        m = head[k]
        scale = Scope(ite(f"(> {m} 0)", m, "1"), unit, roots[k])
        # A fixed rounding error only adds a constant number of levels
        # because strict integer descent was checked on every edge.
        divisors = keep(
            z,
            valid,
            {b: every(k, f"(<= (* {b} {{child}}) (+ {{parent}} {b}))") for b in choices},
        )
        # If the total size of all children drops geometrically above a
        # constant threshold, linear or heavier work sums to its root scale.
        loses_mass = False
        if arity > 1 and not any(e.loops for e in r.edges):
            mass = (
                "(+ 0 "
                + " ".join(ite(hit, positive_part(args[k]), '0') for hit, args in edges)
                + ")"
            )
            loses_mass = not z.refuted(valid, [f"(<= (* 64 {mass}) (+ (* 63 {m}) 1024))"])
        if divisors:
            return valid, Tree(arity, max(divisors), scale, valid, leaf, loses_mass=loses_mass)
        if loses_mass:
            return valid, Tree(arity, 1, scale, valid, leaf, True, True, True)
        contracts = not z.refuted(valid, [every(k, "(<= (* 64 {child}) (+ (* 63 {parent}) 64))")])
        if arity <= 1:
            answer = Tree(arity, 1, scale, valid, leaf, False, contracts)
            if contracts:
                return valid, answer
            continue
        if any(e.loops for e in r.edges):
            continue
        # Nonnegative credits pay for a node and all of its children. The
        # potential is proportional to max(1,m) on the whole feasible range.
        for credit in (
            lambda x: f"(- (* 2 {ite(f'(> {x} 0)', x, '1')}) 1)",
            lambda x: f"(+ 1 {positive_part(x)})",
        ):
            parts = " ".join(ite(hit, credit(args[k]), "0") for hit, args in edges)
            if not z.refuted(valid, [f"(<= (+ 1 {parts}) {credit(m)})"]):
                answer = Tree(arity, 1, scale, valid, leaf, True, contracts)
                if contracts:
                    return valid, answer
                break
    if not answer and r.contract.counts and not any(e.loops for e in r.edges):
        # Descent proves finite height, fixed arity proves finite branching.
        # The inductive count may now supply the bound on the whole tree.
        answer = Tree(arity, 1, unit, valid, leaf, identity=True)
    return valid, answer
