"""Progress on the hits of ONE guard within ONE activation.

The graph contains only forms preserved on *every* continuing step. A seed
rises on returning hits. An edge integrates a nonnegative source on those
hits. Neither the last update nor any progress on skipped visits is required.
"""

from __future__ import annotations

from dataclasses import dataclass, field, replace
from math import inf

from ..bounds.orders import (
    LOG,
    ONE,
    ZERO,
    N,
    Order,
    Scope,
    label,
    logarithm,
    power,
    product,
    quotient,
    root,
    total,
    within,
)
from ..core.ir import FALSE, TRUE, Region, absolute, positive_part
from ..core.smt import Inconclusive, disproved, keep


def degree(path):
    return inf if len(set(path)) < len(path) else len(path)


def walks(edges, seeds):
    """One strongest witness per endpoint. Repeated vertices are productive cycles."""
    paths = {}
    frontier = {f: (f,) for f in seeds}
    while frontier:
        paths.update(frontier)
        following = {}
        for a, path in frontier.items():
            for b in edges.get(a, ()):
                if degree(paths.get(b, ())) == inf:
                    continue
                candidate = (*path, b)
                if b not in following or degree(candidate) > degree(following[b]):
                    following[b] = candidate
        frontier = following
    return paths


@dataclass(frozen=True)
class PowerBound:
    """Per activation: max(0,H-O(startup))^degree * prod(1+|d|) = O(span).

    Terms d must be in the caller's state. span is an order in the current
    scope, never a concrete upper limit. A path is retained for graph bounds.
    """

    span: Order
    degree: int
    factors: tuple[str, ...]
    startup: Order = ONE
    path: tuple = field(default=(), compare=False)

    def peak(self):
        return total(self.startup, root(self.span, self.degree))

    def scaled(self, rate):
        """Multiply by a uniform bound on work per hit, including startup."""
        return PowerBound(
            product(self.span, power(rate, self.degree)),
            self.degree,
            self.factors,
            product(self.startup, rate),
        )


@dataclass
class Growth:
    """Proofs for this region, event and size scope under the original caller.

    caps are magnitude bounds, spans are widths, rates are certified growth
    degrees. Only bounds on the event use entry expressions in caller space.
    """

    region: Region
    event: str
    unit: Scope
    caps: dict = field(default_factory=dict)
    spans: dict = field(default_factory=dict)
    paths: dict = field(default_factory=dict)
    bounds: list[PowerBound] = field(default_factory=list)
    order: Order = None
    reason: str = "unresolved progress"
    path: tuple = ()
    rates: dict = field(default_factory=dict)
    _ranks: dict = field(default_factory=dict)

    def offer(self, cost, why, path=()):
        if self.unit.better(cost, self.order):
            self.order, self.reason, self.path = cost, why, path

    def ranks(self, p, terms):
        """How many hits can have |term| <= t? At most O(1+t^(1/d)).

        A path of degree d forces this spacing in ANY interval of width O(t+1).
        Both the origin and the activation's fixed entry value can serve as
        centers. A productive cycle needs only O(log(2+t)) hits per interval.
        """
        checks = {}
        for t in terms:
            if t in self._ranks:
                continue
            limit = f"(* {p.c.coefficient} (+ 1 {absolute(t)}))"
            for f in self.paths:
                x, start = p.x[f], p.init[f]
                claim = f"(<= {absolute(x)} {limit})"
                if start != '0':
                    dist = absolute(f"(- {x} {start})")
                    claim = f"(or {claim} (<= {dist} {limit}))"
                checks[t, f] = claim
        for t, f in keep(p.z, (self.event,), checks):
            self._ranks.setdefault(t, []).append(f)
        for t in terms:
            self._ranks.setdefault(t, [])
        return {t: max((self.rates[f] for f in self._ranks[t]), default=0) for t in terms}

    def product_rates(self, p, xs, ranks):
        """Two independent lower bounds on a product of normalized factors.

        If their sum dominates the scale, some factor is that large on each
        hit. Its identity can change. Discard the largest rank exponent to
        avoid counting one factor twice.
        """
        degrees = sorted(ranks[x] for x in xs)
        yield sum(degrees), 0
        if len(set(xs)) > 1 and degrees[-2]:
            size = "(+ 1 " + " ".join(map(absolute, xs)) + ")"
            scale = p.sizes.divisors((self.event,), {0: size}).get(0)
            if scale:
                yield sum(degrees[:-1]), scale

    def parameters(self, p, terms):
        """A sample can leave the region only after a uniform lower-bound proof."""
        c = p.c
        samples = {x: p.at_entry(x) for x in terms}
        p.z.sync()
        uniform = keep(
            p.z,
            (self.event,),
            {
                x: f"(<= {absolute(v)} (* {c.coefficient} (+ 1 {absolute(x)})))"
                for x, v in samples.items()
                if c.integer(v) is None and v != 'n'
            },
        )
        return {x: samples[x] for x in uniform}

    def integrate(self, p, paths, *, scale=0, factors=(), extra=0):
        """Propagate the same lower bound all the way to the terminal."""
        for f, path in paths.items():
            d = degree(path) + extra
            self.rates[f] = max(d, self.rates.get(f, 0))
            if f not in self.spans:
                continue
            span = self.spans[f]
            budget = quotient(span, scale) if scale else span
            if factors and d != inf:
                self.bounds.append(PowerBound(budget, d, factors, path=path))
            cost = logarithm(budget) if d == inf else root(budget, d)
            if self.unit.better(cost, self.order):
                why = 'growth ' + ' -> '.join(p.label(x) for x in ((), *path))
                why += ' capped by ' + label(span)
                if extra:
                    why += ' / product growth'
                if scale:
                    why += ' / step of order ' + label((scale, 0))
                self.offer(cost, why, path)

    def seeds(self, p, edges, strict, hit, active):
        # An input expression is a candidate, never a hypothesis about future
        # increments. Prove a common lower bound on ALL returning hits.
        r, c = self.region, p.c
        export = r.parent.kind == 'loop' and not r.at_test
        inputs = set()
        if export:
            deps = c.references(r.post[k] for k in r.pre if r.pre[k] != r.post[k])
            inputs.update(r.initial[k] for k, v in r.pre.items() if v in deps and v != 'n')
        scales = {}
        candidates = sorted(inputs)
        for f in strict:
            for v in (p.init[f], p.at_entry(p.inc[f]), *candidates):
                if c.integer(v) is None:
                    scales[f, v] = f"(<= {absolute(v)} (* {c.coefficient} {p.inc[f]}))"
        p.z.sync()
        proven = keep(p.z, active, scales)
        grouped = {}
        for f, v in proven:
            grouped.setdefault(v, []).append(f)
        fits = {}
        for v, sources in grouped.items():
            paths = walks(edges, sources)
            for f, path in paths.items():
                dist = f"(- {p.x[f]} {p.init[f]})"
                fits[v, path] = f"(<= {dist} (* {c.coefficient} (+ 1 {absolute(v)})))"
            if export and v != 'n':
                self.integrate(p, paths, factors=(v,))
        for v, path in keep(p.z, hit, fits):
            self.offer(ONE, 'growth within a multiple of the step of ' + p.label(path[0]), path)
            break

    def products(self, p, edges, strict, hit, active):
        """For a product P, use |P| both as a budget and as progress.

        For q = trunc(a/b), |q| times the absolute factors of b is at
        most |a|. This also holds vacuously when any factor is zero. Never
        cancel a zero: only a ranked factor can lose O(1) exceptional hits.
        """
        c = p.c
        relevant = c.entry_references([self.event, self.region.guard, *(p.inc[f] for f in strict)])
        rows = list(p.sizes.relations(relevant))
        if not rows:
            return
        terms = dict.fromkeys(x for _, xs in rows for x in xs)
        ranks = self.ranks(p, terms)
        nonzero = keep(p.z, hit, {x: f"(distinct {x} 0)" for x in terms})
        inputs = self.parameters(p, terms) if self.region.parent.kind == 'loop' else {}
        for top, xs in rows:
            missing = [x for x in xs if x not in nonzero]
            if any(not ranks[x] for x in missing):
                continue
            # A factor can grow inside the activation and also dominate a
            # parameter. Try both projections, using each factor only once.
            splits = {}
            for prefer_rank in (True, False):
                fixed = [x for x in xs if x in inputs and (not prefer_rank or not ranks[x])]
                rest = [x for x in xs if x not in fixed]
                for key in self.product_rates(p, rest, ranks):
                    splits[key] = tuple(inputs[x] for x in fixed)
            ranked = any(d for d, _ in splits)
            if not ranked and not any(splits.values()):
                continue
            present = (*hit, *(f"(distinct {x} 0)" for x in missing))
            span = p.sizes.ranges(present, {top: top}).get(top) if ranked else None
            paid = keep(
                p.z,
                active,
                {f: f"(<= {absolute(top)} (* {c.coefficient} {p.inc[f]}))" for f in strict},
            )
            for (d, scale), factors in splits.items():
                if d and span is not None:
                    budget = quotient(span, scale) if scale else span
                    cost = logarithm(budget) if d == inf else root(budget, d)
                    self.offer(cost, f"product growth of degree {d} bounded by " + label(budget))
                    if factors and d != inf:
                        startup = ONE if missing else ZERO
                        self.bounds.append(PowerBound(budget, d, factors, startup))
                # Summing the product as a lower bound on the step over
                # any interval of h hits adds one to its degree.
                if paid:
                    self.integrate(p, walks(edges, paid), scale=scale, factors=factors, extra=d)

    def contraction(self, p, strict, hit, active):
        # Positive distance -F decreases by a fixed fraction on returning hits.
        dec = keep(p.z, hit, {f: f"(< {p.x[f]} 0)" for f in strict if f in self.caps})
        factors = sorted({2, 3, 64, *[k for k in self.region.literals if 2 <= k <= 64]})
        shrink = keep(
            p.z,
            active,
            {(f, d): f"(>= (* {d} {p.y[f]}) (* {d - 1} {p.x[f]}))" for f in dec for d in factors},
        )
        for f, d in shrink:
            self.offer(logarithm(self.caps[f]), f"contraction {d - 1}/{d} of -({p.label(f)})", (f,))

    def prove(self, p):
        hit, active = (self.event,), (self.event, self.region.next_body)
        if self.event == FALSE or disproved(p.z, hit):
            self.offer(ZERO, "infeasible event")
            return
        if disproved(p.z, active):
            self.offer(ONE, "no return after event")
            return
        strict = keep(p.z, active, {f: f"(>= {p.inc[f]} 1)" for f in p.possible})
        self.caps = p.sizes.ranges(hit, {f: p.x[f] for f in p.possible})
        if not strict:
            return
        sources = keep(p.z, hit, {f: f"(>= {p.x[f]} 0)" for f in p.possible if len(f) == 1})
        edges = {}
        frontier = [f for f in strict if f in sources]
        while frontier:
            candidates = {
                (a, b): f"(>= (* 64 {p.inc[b]}) {p.x[a]})" for a in frontier for b in p.possible
            }
            for a in frontier:
                edges[a] = []
            for a, b in keep(p.z, active, candidates):
                edges[a].append(b)
            frontier = list(
                dict.fromkeys(
                    b for a in frontier for b in edges[a] if b in sources and b not in edges
                )
            )
        self.paths = walks(edges, strict)
        self.spans = self.caps.copy()
        self.integrate(p, self.paths)
        if self.event == TRUE:
            # These concrete counts can also be paid out of a parent's potential.
            limits = keep(
                p.z, hit, {(f, k): f"(<= {p.x[f]} {k})" for f in strict for k in ('0', '(- 1)')}
            )
            for f in sorted(strict, key=lambda a: (len(a), sum(abs(v) for _, v in a))):
                if (f, '0') in limits:
                    cap = '0' if (f, '(- 1)') in limits else '1'
                    p.weights.append((positive_part(f"(- {cap} {p.init[f]})"), p.label(f)))
        try:
            self.refine(p, edges, strict, hit, active)
        except Inconclusive:
            # The unweighted walks, caps and concrete counts remain valid.
            p.stats['growth_inconclusive'] += 1
        # Coordinate indices belong to p. Keep names for inspection and only
        # entry-state terms for calculation after this solver is closed.
        self.bounds = [
            replace(b, path=tuple(map(p.label, b.path))) for b in dict.fromkeys(self.bounds)
        ]

    def refine(self, p, edges, strict, hit, active):
        # A width suffices for growth. It does not bound the coordinate
        # itself and cannot justify a contraction or a reset budget.
        distances = {
            f: positive_part(f"(- {p.x[f]} {p.init[f]})")
            for f in self.paths
            if f not in self.caps and p.init[f] != '0'
        }
        widths = p.sizes.ranges(hit, distances)
        self.spans.update(widths)
        self.integrate(p, {f: self.paths[f] for f in widths})
        if self.order not in (ONE, LOG):
            if any(f in self.paths and not within(b, N) for f, b in self.spans.items()):
                powers = p.sizes.divisors(active, {f: p.inc[f] for f in strict})
                for d in sorted(set(powers.values())):
                    self.integrate(p, walks(edges, [f for f in powers if powers[f] >= d]), scale=d)
            self.contraction(p, strict, hit, active)
        if self.order != ONE:
            self.seeds(p, edges, strict, hit, active)
        if self.order != ONE and p.sizes.roots:
            self.products(p, edges, strict, hit, active)
