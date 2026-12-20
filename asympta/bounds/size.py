"""Scoped, uniform bounds on values of the symbolic transition.

Each nonnegative term in a basis has a local or mixed order. The term is a
concrete expression, not an assertion that its coefficient is one. A linear
query can use a fixed multiple of the sum of all terms of no larger order.
"""

from collections import defaultdict

from ..core.ir import TRUE, absolute, ite, positive_part
from ..core.smt import keep
from .orders import ONE, ZERO, N, lift, product, quotient, root, total, within


class Sizes:
    """One solver, one size parameter, one activation context. Facts may strengthen."""

    def __init__(self, c, z, unit, context, uses):
        self.c, self.z, self.unit, self.context = c, z, unit, context
        self.products = {}
        self.quotients = {}
        self.roots = {}
        self.cache = {}
        self.proven = {}
        self.visible = live = c.entry_references([*context, *uses])
        for v in c.factors:
            if v in live and v in c.control:
                self.products[v] = c.factors[v]
        for v in c.quotients:
            if v in live and v in c.control:
                self.quotients[v] = c.dependencies[v]
        for upper, factors in self.relations(live & c.control):
            self.add_root(upper, factors)
        self.z.sync()

    def relations(self, live):
        """Exact products and truncating quotients both give |product| <= |upper|.

        Chaining |q| |b| <= |a| needs no sign assumptions or cancellation.
        Consumers must prove nonzero factors before using the converse.
        """
        for v, xs in self.c.factors.items():
            if v in live:
                yield v, xs
        for q in self.c.quotients:
            if q not in live:
                continue
            v, xs = q, (q,)
            while v in self.c.quotients:
                v, den = self.c.quotients[v]
                xs = (*den, *xs)
                yield v, xs

    def add_root(self, upper, factors):
        # min(max(0,x_i))^d <= max(0, upper), including inactive/negative cases.
        values = iter(dict.fromkeys(factors))
        low = next(values)
        for value in values:
            low = self.c.bind(ite(f"(<= {low} {value})", low, value))
        self.roots[upper, factors] = positive_part(low)

    def strengthen(self, facts):
        self.z.sync()
        self.z.send("(assert (and true " + " ".join(facts) + "))")
        self.visible.update(self.c.references(facts))
        self.cache.clear()

    def ceilings(self, basis):
        groups = defaultdict(list)
        for expr, order in basis.items():
            groups[order].append(expr)

        def cap(terms):
            # This coefficient only limits proof search. Failure gives no bound.
            return f"(* {self.c.coefficient} (+ 0 {' '.join(terms)}))"

        terms, used, bound = [], [], ZERO
        for order in sorted(groups, key=self.unit.key):
            used.append(order)
            terms.extend(groups[order])
            bound = total(bound, order)
            # A lower peak at the root need not mean lower work near the leaves.
            # First try terms dominated at every frame, then their whole sum.
            if not within(bound, order):
                yield order, cap(x for k in used if within(k, order) for x in groups[k])
            yield bound, cap(terms)

    def linear(self, basis, assumptions, values):
        # Assertions in this region only strengthen. An unconditional bound
        # from an earlier round still applies under any additional guard.
        known = {k: self.proven[v] for k, v in values.items() if v in self.proven}
        result = {}
        for order, cap in self.ceilings(basis):
            pending = {
                k: f"(and (<= (- {cap}) {v}) (<= {v} {cap}))"
                for k, v in values.items()
                if k not in result and (k not in known or not within(known[k], order))
            }
            if not pending:
                continue
            result.update(
                dict.fromkeys(keep(self.z, (*self.context, *assumptions), pending), order)
            )
        for k, order in result.items():
            self.unit.improve(known, k, order)
            if not assumptions:
                self.unit.improve(self.proven, values[k], order)
        return known

    def divisors(self, assumptions, values):
        """Prove v >= c * m^k, for some c > 0, on the specified visits.

        An upper bound on v cannot justify cancellation. Check positive
        progress directly against the unit and products of growing factors.
        """
        if not values:
            return {}
        ctx = (*self.context, *assumptions)
        anchors = {self.unit.term: 1}
        factors = {
            x: f"(>= (* 1024 {absolute(x)}) {self.unit})"
            for xs in self.products.values()
            for x in xs
        }
        large = keep(self.z, ctx, factors)
        for v, xs in self.products.items():
            if all(x in large for x in xs):
                anchors[absolute(v)] = len(xs)
        certified = keep(
            self.z,
            ctx,
            {(i, a): f"(>= (* 1024 {v}) {a})" for i, v in values.items() for a in anchors},
        )
        result = {}
        for i, a in certified:
            result[i] = max(anchors[a], result.get(i, 0))
        return result

    def basis(self, assumptions=()):
        if assumptions and not self.roots:
            return self.basis()
        if assumptions in self.cache:
            return self.cache[assumptions]
        if assumptions:
            basis = self.basis().copy()
        else:
            basis = {'1': ONE}
            current, depth = self.unit, 0
            while current:
                anchors = [(current.term, N)]
                anchors.extend(
                    (v, k)
                    for (scope, k), v in self.c.magnitudes.items()
                    if scope == current and v in self.visible
                )
                for term, order in anchors:
                    for _ in range(depth):
                        order = lift(order)
                    basis[term] = order
                current, depth = current.outer, depth + 1
        needs = {x for factors in self.products.values() for x in factors}
        needs.update(positive_part(upper) for upper, _ in self.roots)
        divisors = self.divisors(
            assumptions, {q: absolute(d) for q, (_, d) in self.quotients.items()}
        )
        needs.update(self.quotients[q][0] for q in divisors)
        # Each round reads only certified sizes from the previous round. Limit
        # cyclic refinements to a path through the nonlinear operations.
        for _ in range(len(self.roots)):
            sizes = self.linear(basis, assumptions, {x: x for x in sorted(needs)})
            changed = False
            for v, factors in self.products.items():
                order = ONE
                for x in factors:
                    order = product(order, sizes.get(x))
                changed |= self.unit.improve(basis, absolute(v), order)
            for q, degree in divisors.items():
                num = self.quotients[q][0]
                if num in sizes:
                    changed |= self.unit.improve(basis, absolute(q), quotient(sizes[num], degree))
            for (upper, factors), low in self.roots.items():
                order = root(sizes.get(positive_part(upper)), len(factors))
                changed |= self.unit.improve(basis, low, order)
            if not changed:
                break
        self.cache[assumptions] = basis
        return basis

    def ranges(self, assumptions, values):
        if not values:
            return {}
        assumptions = tuple(x for x in assumptions if x != TRUE)
        return self.linear(self.basis(assumptions), assumptions, values)

    def accumulate(self, delta, order, changes, visits, split):
        """Charge each change to the first envelope large enough to cover it.

        The i-th bucket is a subset of the visits exceeding envelope i-1.
        Such visits may be much rarer than all nonzero changes.
        """
        count = visits(changes)[0]
        coarse = product(order, count)
        if not split or order == ONE or count in (ZERO, ONE, None):
            return coarse
        levels = []
        for level, cap in self.ceilings(self.basis()):
            if not self.unit.better(level, order):
                break
            levels.append((level, cap))
        # Sum from the most expensive bucket. Once the partial sum reaches
        # the unsplit bound, no cheaper bucket can make the total smaller.
        accumulated = ZERO
        for level, cap in reversed(levels):
            hits = visits(f"(> {absolute(delta)} {cap})")[0]
            accumulated = total(accumulated, product(order, hits))
            if not self.unit.better(accumulated, coarse):
                return coarse
            order = level
        refined = total(accumulated, product(order, count))
        return refined if self.unit.better(refined, coarse) else coarse

    def witness(self, order):
        """A uniform envelope for exporting a proved size into another scope."""
        return self.c.magnitude(self.unit, ONE if order == ZERO else order)


def return_size(z, r, c, context, tree):
    """Prove an envelope for every subtree, with child results unconstrained.

    The positive excess over the sum of enabled child magnitudes telescopes.
    A direct bound on the return is independent of that sum. A single chain
    pays its leaf's excess only once, even if the leaf has a large fixed input.
    """
    children = " ".join(ite(e.enabled, absolute(e.result), "0") for e in r.edges)
    value = absolute(r.return_expr)
    excess = positive_part(f"(- {value} (+ 0 {children}))")
    sizes = Sizes(c, z, tree.unit, context, [excess])
    work = sizes.ranges((), {"direct": value, "extra": excess})
    local = work.get("extra")
    order = tree.subtree(local)
    if tree.arity == 1 and tree.unit.better(local, order):
        internal = sizes.ranges((f"(not {tree.leaf})",), {"extra": excess})
        split = total(local, tree.subtree(internal.get("extra")))
        if tree.unit.better(split, order):
            order = split
    return work["direct"] if tree.unit.better(work.get("direct"), order) else order
