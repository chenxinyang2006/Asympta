"""Rational polynomial/log orders. A negative first coordinate denotes zero.

A pair is local to the current scale. In a recursive frame we can also have
sums of local monomials with coefficients bounded in the enclosing scope.
Only the local factors contract along the edges of this call tree.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as Q

ZERO = (-1, 0)
ONE = (0, 0)
LOG = (0, 1)
N = (1, 0)
UNKNOWN = None


@dataclass(frozen=True)
class Series:
    terms: tuple  # (local power pair, outer order), highest local degree first


Order = tuple | Series | None


def terms(work):
    return work.terms if isinstance(work, Series) else ((work, ONE),)


def lift(outer):
    """A bound independent of the current frame size."""
    if outer in (ZERO, ONE, UNKNOWN):
        return outer
    return Series(((ONE, outer),))


def within(a, b):
    """Sufficient comparison for *all* sizes of each enclosing scope."""
    if not isinstance(a, Series) and not isinstance(b, Series):
        return a <= b
    return all(any(i <= j and within(x, y) for j, y in terms(b)) for i, x in terms(a))


def polynomial(items):
    groups = {}
    for degree, coefficient in items:
        groups[degree] = total(groups.get(degree, ZERO), coefficient)
    # Only drop a term when both its local factor and its coefficient are covered.
    out = []
    for degree in sorted(groups, reverse=True):
        coeff = groups[degree]
        if any(within(coeff, prior) for _, prior in out):
            continue
        out.append((degree, coeff))
    if len(out) == 1 and out[0][1] == ONE:
        return out[0][0]
    return Series(tuple(out))


def total(*bounds):
    """Finite sum. Every contribution must be bounded."""
    if UNKNOWN in bounds:
        return UNKNOWN
    if not any(isinstance(b, Series) for b in bounds):
        return max(bounds, default=ZERO)
    return polynomial(t for b in bounds if b != ZERO for t in terms(b))


def product(a, b):
    if ZERO in (a, b):
        return ZERO
    if UNKNOWN in (a, b):
        return UNKNOWN
    if a == ONE or b == ONE:
        return b if a == ONE else a
    if isinstance(a, Series) or isinstance(b, Series):
        return polynomial((product(i, j), product(x, y)) for i, x in terms(a) for j, y in terms(b))
    return a[0] + b[0], a[1] + b[1]


def power(work, exponent):
    if not exponent:
        return ONE
    if work in (ZERO, UNKNOWN, ONE):
        return work
    if isinstance(work, Series):
        return polynomial((power(i, exponent), power(c, exponent)) for i, c in work.terms)
    return work[0] * exponent, work[1] * exponent


def root(order, degree):
    return power(order, Q(1, degree))


def quotient(work, degree):
    """Bound 1 + |work| / m^degree for a certified positive denominator."""

    def reduced(a, b):
        return (a - degree, b) if a >= degree else ONE

    return polynomial((reduced(*i), c) for i, c in terms(work))


def logarithm(work):
    """Cap iterated logs by one log, without moving them to a smaller scale."""
    if work in (ZERO, ONE):
        return ONE
    if work is UNKNOWN:
        return UNKNOWN
    if isinstance(work, Series):
        return total(*(total(logarithm(i), lift(logarithm(c))) for i, c in work.terms))
    return LOG


def substitute(work, size):
    """Evaluate the local factors at the root size, keeping outer coefficients."""
    if work in (ZERO, UNKNOWN):
        return work
    # A local scale is at least one, including a nonpositive initial measure.
    m = ONE if size == ZERO else size
    return total(
        *(product(product(power(m, a), power(logarithm(m), b)), c) for (a, b), c in terms(work))
    )


@dataclass(frozen=True)
class Scope:
    term: str
    outer: Scope | None = None
    size: Order = N

    def __str__(self):
        return self.term

    def project(self, work):
        if not self.outer:
            return work
        return self.outer.project(substitute(work, self.size))

    def key(self, work):
        """Order *alternative proofs* by peak, then by work at constant size.

        This preference never certifies a comparison between two functions.
        Incomparable contributions must still be combined with total().
        """
        if not self.outer:
            return work
        return self.project(work), self.outer.project(substitute(work, ONE))

    def better(self, new, old):
        return new is not None and (old is None or self.key(new) < self.key(old))

    def improve(self, table, expr, order):
        if not self.better(order, table.get(expr)):
            return False
        table[expr] = order
        return True


def label(pair, depth=0):
    if pair is None:
        return "unknown"
    if pair == ZERO:
        return "zero"
    if isinstance(pair, Series):
        parts = []
        for i, c in pair.terms:
            parts.append(" ".join(p for p in [label(i, depth), label(c, depth + 1)] if p != "1"))
        return "(" + " + ".join(parts) + ")"

    def factor(base, e):
        if e == 0:
            return ""
        return base if e == 1 else f"{base}^({e})"

    name = f"outer{depth}" if depth else "n"
    log = f"log({name})" if depth else "log"
    return " ".join(filter(None, [factor(name, pair[0]), factor(log, pair[1])])) or "1"


def from_chain(depth):
    return root(N, depth) if depth else UNKNOWN


def segmented(decrease, doubling, size=N):
    # If the decrease count is D, the number of epochs is at most D+1.
    # For additive progress use sqrt(n(D+1)). Doubling costs a log per epoch.
    pieces = max(ONE, decrease)
    if doubling:
        return product(pieces, logarithm(size))
    return root(product(pieces, N), 2)
