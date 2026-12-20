"""Sum certified local costs over the hits of a caller's event."""

from dataclasses import dataclass, replace
from fractions import Fraction
from math import inf

from ..bounds.orders import ZERO, Order, logarithm, power, product, quotient, root, total
from ..core.ir import absolute
from ..core.smt import keep
from .growth import PowerBound


@dataclass
class Payment:
    """One total in the current scope, with optional bounds for its caller."""

    order: Order = None
    reason: str = ""
    bounds: tuple[PowerBound, ...] = ()

    def offer(self, unit, order, reason):
        if unit.better(order, self.order):
            self.order, self.reason = order, reason


def sum_power(bound, times, exponent, remaining=()):
    """Sum O(startup + span^(1/p) / k^(exponent/p)), including the first hit.

    Keep the result in the same representation. Any remaining denominator
    factors have a separately proved lower bound uniform over this activation.
    """
    p, span = bound.degree, bound.span
    if exponent == p:
        span = product(span, power(logarithm(times), p))
    elif exponent < p:
        span = product(span, power(times, p - exponent))
    return PowerBound(span, p, remaining, product(times, bound.startup))


def cost_bounds(p, guard, weights):
    """Bound a concrete cost by one factor of a proved product inequality."""
    c = p.c
    if not weights or not (c.factors or c.quotients):
        return
    uses = [x for x, *_ in p.r.arithmetic if x in c.control]
    uses.extend(w for w, _ in weights)
    rows = list(p.sizes.relations(c.entry_references(uses)))
    if not rows:
        return
    hit = (guard,)
    sizes = p.sizes.ranges(hit, {top: top for top, _ in rows})
    nonzero = keep(
        p.z, hit, {x: f"(distinct {x} 0)" for top, xs in rows if top in sizes for x in xs}
    )
    options = {}
    for top, xs in rows:
        if top not in sizes:
            continue
        for i, x in enumerate(xs):
            others = xs[:i] + xs[i + 1 :]
            if all(t in nonzero for t in others):
                options.setdefault(x, []).append(PowerBound(sizes[top], 1, others))
    covered = keep(
        p.z,
        hit,
        {
            (x, i): f"(<= {w} (* {c.coefficient} (+ 1 {absolute(x)})))"
            for x in options
            for i, (w, _) in enumerate(weights)
        },
    )
    for x in dict.fromkeys(x for x, _ in covered):
        yield from options[x]


def sum_costs(p, growth, weights, bounds, peak, export, result):
    """Reorder by the minimum normalized factor, not by execution time.

    For each factor of degree d, O(t) hits have 1+|x| < t^d. A finite
    union still has O(t) hits. Thus the k-th product in this ordering is
    Omega(k^sum(d)), without independence or a common temporal direction.
    """
    event = growth.event
    costs = [*bounds, *cost_bounds(p, event, weights)]
    if not costs:
        return
    times = p.bound(event)[0]
    if times == ZERO:
        return
    terms = dict.fromkeys(x for b in costs for x in b.factors)
    ranks = growth.ranks(p, terms)
    fixed = {}
    if export and p.r.parent.kind == 'loop' and not p.r.at_test:
        fixed = growth.parameters(p, [x for x in terms if not ranks[x]])
    lifted = {}
    # A pair of effective bounds can switch order. Split the sum where
    # A/k^a = B/k^b. Both bounds must cover the SAME cost on ALL hits.
    slow, fast = {}, {}
    if peak is not None:
        slow[0, peak, ZERO] = None
    for source in costs:
        terms = [x for x in source.factors if x not in fixed]
        for d, scale in growth.product_rates(p, terms, ranks):
            bound = replace(source, span=quotient(source.span, scale)) if scale else source
            k = bound.degree
            remaining = tuple(fixed[x] for x in bound.factors if x in fixed)
            summed = sum_power(bound, times, d, remaining)
            if d:
                reason = 'exponential growth' if d == inf else f'denominator power {Fraction(d, k)}'
                result.offer(p.unit, summed.peak(), 'sum over hits with ' + reason)
            if remaining and summed.peak() is not None:
                lifted[summed] = None
            if d != k and d != inf:
                item = Fraction(d, k), root(bound.span, k), bound.startup
                (slow if d < k else fast)[item] = None
    for a, left, base in slow:
        for b, right, other in fast:
            w = (1 - a) / (b - a)
            tail = product(power(left, 1 - w), power(right, w))
            result.offer(
                p.unit,
                total(product(times, total(base, other)), tail),
                "sum of clipped inverse powers",
            )
    result.bounds = tuple(lifted)
