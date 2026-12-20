"""Guarded single-step relations. Symbols are generated, C++ names never enter SMT."""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from ..transitions.closure import Charge
    from ..transitions.growth import Growth
    from ..transitions.loops import LoopRelation

COMPARISON = re.compile(r"\((<=|>=|<|>|=|distinct) (\w+) (\w+)\)")
SIZE = '@input'
TRUE, FALSE = "true", "false"


def neg(a):
    return {TRUE: FALSE, FALSE: TRUE}.get(a, f"(not {a})")


def both(a, b):
    if FALSE in (a, b):
        return FALSE
    if a == TRUE:
        return b
    return a if b == TRUE or a == b else f"(and {a} {b})"


def either(a, b):
    if TRUE in (a, b):
        return TRUE
    if a == FALSE:
        return b
    return a if b == FALSE or a == b else f"(or {a} {b})"


def ite(test, yes, no):
    if test == TRUE or yes == no:
        return yes
    return no if test == FALSE else f"(ite {test} {yes} {no})"


def number(c):
    return str(c) if c >= 0 else f"(- {-c})"


def absolute(x):
    return ite(f"(>= {x} 0)", x, f"(- {x})")


def positive_part(x):
    return ite(f"(> {x} 0)", x, "0")


@dataclass(frozen=True, slots=True)
class Site:
    line: int
    column: int
    kind: str


class Circuit:
    """All equalities define fresh symbols. Path facts are scoped to their region."""

    def __init__(self):
        self.smt = ["(set-logic QF_LIA)", "(declare-const n Int)"]
        self.defs = {}
        # Opaque operations have operands for slicing, but no replayable definition.
        self.dependencies = {}
        self.sorts = {}
        self.magnitudes = {}
        self.common = {}
        self.constants = {}
        self.names = {SIZE: 'n'}
        self.products = {}
        self.factors = {}
        self.quotients = {}
        self.coefficient = 1024
        self.affine_unknown = 0

    def fresh(self, sort="Int", expr=None):
        s = f"s{len(self.defs)}"
        decl = f"(declare-const {s} {sort})"
        if expr is not None:
            decl += f" (assert (= {s} {expr}))"
        self.smt.append(decl)
        self.defs[s] = expr
        self.sorts[s] = sort
        return s

    def integer(self, value):
        if value.isdecimal():
            return int(value)
        if value.startswith('(- ') and value.endswith(')') and value[3:-1].isdecimal():
            return -int(value[3:-1])
        return self.constants.get(value)

    def bind(self, expr, sort="Int"):
        if expr.isalnum():
            return expr
        if expr not in self.common:
            self.common[expr] = self.fresh(sort, expr)
            if sort == "Int" and (value := self.integer(expr)) is not None:
                self.constants[self.common[expr]] = value
        return self.common[expr]

    def flag(self, expr=None):
        return self.fresh("Bool") if expr is None else self.bind(expr, "Bool")

    def product(self, a, b):
        # Repeated multiplication of the same SSA operands has the same value.
        factors = self.factors.get(a, (a,)) + self.factors.get(b, (b,))
        key = tuple(sorted(factors if len(factors) <= 12 else (a, b)))
        if key in self.products:
            return self.products[key]
        x = self.products[key] = self.fresh()
        self.factors[x] = key
        self.dependencies[x] = (a, b)
        self.smt.append(f"(assert (=> (and (> {a} 0) (> {b} 0)) (and (>= {x} {a}) (>= {x} {b}))))")
        return x

    def quotient(self, a, b):
        q = self.fresh()
        self.quotients[q] = (a, self.factors.get(b, (b,)))
        self.dependencies[q] = (a, b)
        self.smt.append(f"(assert (=> (and (>= {a} 0) (> {b} 0)) (and (>= {q} 0) (<= {q} {a}))))")
        return q

    def magnitude(self, unit, order):
        """An independent positive witness of a uniform asymptotic bound."""
        key = unit, order
        if key not in self.magnitudes:
            name = self.fresh()
            self.magnitudes[key] = name
            self.smt.append(f"(assert (>= {name} 1))")
        return self.magnitudes[key]

    def replay(self, expression, substitutions):
        """Re-evaluate a test in another state, with independent opaque reads."""
        return self.frame(substitutions, self.bind, self.fresh)(expression)

    def frame(self, substitutions, bind, fresh):
        """Share values within one replay, keeping opaque reads fresh across states."""
        cache = dict(substitutions)

        def clone(match):
            x = match.group()
            if x not in cache:
                rhs = self.defs[x]
                if rhs is not None:
                    cache[x] = bind(expand(rhs), self.sorts[x])
                else:
                    cache[x] = fresh(self.sorts[x])
            return cache[x]

        def expand(expression):
            return re.sub(r'\bs[0-9]+\b', clone, expression)

        return expand

    def dependencies_of(self, expressions):
        """Backward slice crossing loop entry, exit and call boundaries."""
        live = self.references(expressions)
        frontier = live.copy()
        while frontier:
            more = self.references(v for x in frontier for v in self.links.get(x, ()))
            frontier = more - live
            live.update(frontier)
        return live

    def entry_references(self, expressions):
        """Follow pure expressions and incoming arguments for candidate discovery."""
        live = self.references(expressions)
        pending = live
        while pending:
            pending = self.references(self.origins[x] for x in pending if x in self.origins) - live
            live.update(pending)
        return live

    def references(self, exprs):
        """Transitive input symbols of a slice. Used for search, never as a proof."""
        pending = list(exprs)
        seen = set()
        while pending:
            for x in re.findall(r'\bs[0-9]+\b', pending.pop()):
                if x not in seen:
                    seen.add(x)
                    if self.defs[x]:
                        pending.append(self.defs[x])
                    else:
                        pending.extend(self.dependencies.get(x, ()))
        return seen


@dataclass
class Event:
    site: Site
    enabled: str
    final_test: bool = False
    return_frame: tuple | None = field(default=None, repr=False)


@dataclass
class Edge:
    enabled: str
    args: dict[str, str]
    result: str
    loops: tuple[Region, ...] = ()


@dataclass
class Contract:
    """Facts exported by one activation, with proof scope made explicit."""

    general: list[str] = field(default_factory=list)  # arbitrary arguments
    local: list[str] = field(default_factory=list)  # only this caller context
    counts: dict[str, str] = field(default_factory=dict)
    charges: dict[tuple, Charge] = field(default_factory=dict)
    weights: list[tuple[str, str]] = field(default_factory=list)
    growth: dict[str, Growth] = field(default_factory=dict)  # local to this caller
    relation: LoopRelation | None = None
    returns: tuple | None = None
    finite: bool = False


@dataclass(eq=False)
class Region:
    # 'entry' is straight-line code, 'loop' has a back edge, 'rec' has call edges.
    kind: str
    enter: str = TRUE
    events: list[Event] = field(default_factory=list)
    children: list[Region] = field(default_factory=list)
    initial: dict[str, str] = field(default_factory=dict)
    pre: dict[str, str] = field(default_factory=dict)
    post: dict[str, str] = field(default_factory=dict)
    guard: str = TRUE
    back: str = TRUE
    next_body: str = TRUE
    final_fact: str | None = None
    return_expr: str | None = None
    call_result: str | None = None
    facts: list[str] = field(default_factory=list)
    edges: list[Edge] = field(default_factory=list)
    literals: set[int] = field(default_factory=set)
    losses: set[str] = field(default_factory=set)
    invalid: str = ""
    parent: Region | None = field(default=None, repr=False)
    at_test: bool = False
    arithmetic: list[tuple] = field(default_factory=list)
    # A failed pre-test can write to the caller even when there were no bodies.
    failed: dict[str, str] = field(default_factory=dict)
    return_guard: str = FALSE
    exit_return: str | None = None
    exit_value: str | None = None

    outputs: dict[str, str] = field(default_factory=dict)
    requested_counts: set[str] = field(default_factory=set)

    is_range: bool = False
    range_length: str | None = None
    contract: Contract = field(default_factory=Contract, repr=False)

    @property
    def lost_control(self):
        return not self.losses.isdisjoint({'unsupported control region', 'unstructured jump'})

    @property
    def test_writes(self):
        return bool(self.failed)

    def controls(self):
        yield from (self.enter, self.guard, self.back)
        if self.range_length:
            yield self.range_length
        for edge in self.edges:
            yield edge.enabled
            yield from edge.args.values()

    def step_facts(self):
        """Only nested activations contribute to a step, never its own exit."""
        for child in self.children:
            when = child.enter if child.at_test else both(self.guard, child.enter)
            for fact in child.contract.general:
                yield fact if when == TRUE else f"(=> {when} {fact})"

    def guarded(self, facts):
        return [x if self.enter == TRUE else f"(=> {self.enter} {x})" for x in facts]

    def sites(self):
        yield from (e.site for e in self.events)
        for child in self.children:
            yield from child.sites()
