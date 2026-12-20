"""The same back-edge relation describes an arbitrary prefix and a completed loop.

K counts only returning steps. H counts guarded events on those steps. S holds
the sums of source coordinates. A completed activation also has a terminal
transition, which can be a failed test, a break, a return, or a failed do-test.
"""

from __future__ import annotations

from dataclasses import dataclass

from ..core.ir import COMPARISON, FALSE, TRUE, both, ite, neg, positive_part
from ..core.smt import conjunction, keep
from ..invariants.affine import constraints, hull


def difference(a, b):
    return f"(- {a} {b})"


@dataclass
class Prefix:
    steps: str
    hits: dict[str, str]
    sums: dict[str, str]
    columns: list[str]
    facts: list[str]

    def identities(self, rows):
        return constraints(rows, self.columns, constant=self.steps)


class LoopRelation:
    def __init__(self, r, circuit):
        self.r, self.c = r, circuit
        self.changed = [k for k in r.pre if r.pre[k] != r.post[k]]
        self.keys = [k for k in self.changed if r.pre[k] in circuit.control]
        guards = {e.enabled for e in r.events if not e.final_test}
        guards.update(r.requested_counts)
        guards.update(q.enter for q in r.children if not q.at_test)
        self.events = sorted(guards - {TRUE, FALSE})
        self.rows, self.extra, self.directions = [], [], {}
        self.exit = None
        self.head = None
        self.counts = {}
        self.terminal = None

    def frame(self, state):
        if state is self.r.pre:
            return lambda expr: expr
        subst = {self.r.pre[k]: v for k, v in state.items()}
        return self.c.frame(subst, self.c.bind, self.c.fresh)

    def state(self):
        return {k: self.c.fresh() if k in self.changed else v for k, v in self.r.initial.items()}

    def observations(self):
        """Only a function of the head state can telescope across successive steps."""
        r, c = self.r, self.c
        changed = {r.pre[k] for k in self.changed}
        obs, ranks = set(), set(changed)
        inputs = set(r.pre.values())
        reach = c.references([r.guard, r.back, *self.events])
        for v in sorted(reach):
            if v in inputs or c.defs[v] is None:
                continue
            refs = c.references([v])
            if changed.isdisjoint(refs) or any(c.defs[x] is None for x in refs - inputs):
                continue
            obs.add(v if c.sorts[v] == "Int" else ite(v, "1", "0"))
            for op, a, b in COMPARISON.findall(c.defs[v]):
                if op in ("=", "distinct"):
                    for d in (difference(a, b), difference(b, a)):
                        obs.update((positive_part(d), positive_part(f"(+ 1 {d})")))
                else:
                    d = difference(b, a) if op.startswith("<") else difference(a, b)
                    ranks.add(d)
                    obs.add(positive_part(d if len(op) == 1 else f"(+ 1 {d})"))
        return sorted(obs), sorted(ranks)

    def invariant(self, state):
        return conjunction(*(f"({op} {state[k]} {self.r.initial[k]})" for k, op in self.directions))

    def step(self, z, context):
        """Project the returning path onto displacement, event and source columns."""
        r = self.r
        post = self.frame(r.post)
        vector = [
            *(difference(r.post[k], r.pre[k]) for k in self.changed),
            *(ite(e, "1", "0") for e in self.events),
            *(r.pre[k] for k in self.keys),
            *(difference(post(q), q) for q in self.extra),
        ]
        z.sync()
        return hull(z, (*context, r.back), vector) if vector else []

    def prefix(self, state, *, last=False):
        r, c = self.r, self.c
        k = c.fresh()
        hits = {e: c.fresh() for e in self.events}
        sums = {x: c.fresh() for x in self.keys}
        start, end = self.frame(r.initial), self.frame(state)
        zero = conjunction(
            f"(= {k} 0)",
            *(f"(= {state[x]} {r.initial[x]})" for x in self.changed),
            *(f"(= {v} 0)" for v in sums.values()),
        )
        positive = [f"(> {k} 0)", start(r.guard)]
        if last:
            prev = self.state()
            before = self.frame(prev)
            positive.extend(
                [
                    self.invariant(prev),
                    before(r.guard),
                    before(r.back),
                    *(f"(= {before(r.post[x])} {state[x]})" for x in self.changed),
                ]
            )
        columns = [
            *(difference(state[x], r.initial[x]) for x in self.changed),
            *hits.values(),
            *sums.values(),
            *(difference(end(q), start(q)) for q in self.extra),
        ]
        facts = [
            f"(or {zero} {conjunction(*positive)})",
            self.invariant(state),
            *(f"(<= 0 {v} {k})" for v in hits.values()),
        ]
        prefix = Prefix(k, hits, sums, columns, facts)
        facts.extend(prefix.identities(self.rows))
        return prefix

    def complete(self):
        r = self.r
        state = self.state()
        prefix = self.exit = self.prefix(state, last=True)
        end = self.frame(state)
        exiting = both(end(r.guard), neg(end(r.back)))
        done = conjunction(
            neg(end(r.guard)),
            *(
                f"(= {o} {end(r.failed[x]) if x in r.failed else state[x]})"
                for x, o in r.outputs.items()
            ),
        )
        abrupt = conjunction(exiting, *(f"(= {o} {end(r.post[x])})" for x, o in r.outputs.items()))
        facts = [*prefix.facts, f"(or {done} {abrupt})"]
        if r.exit_return:
            facts.append(f"(= {r.exit_return} {both(exiting, end(r.return_guard))})")
            if r.return_expr:
                facts.append(f"(=> {r.exit_return} (= {r.exit_value} {end(r.return_expr)}))")
        self.terminal = state, end, exiting
        self.counts = {
            e: f'(+ {h} {ite(both(exiting, end(e)), "1", "0")})' for e, h in prefix.hits.items()
        }
        self.counts[TRUE] = f'(+ {prefix.steps} {ite(exiting, "1", "0")})'
        self.counts[FALSE] = '0'
        return facts

    def prepare(self, z):
        r = self.r
        self.extra, ranks = self.observations()
        self.directions = keep(
            z,
            (*r.facts, r.guard, r.back),
            {
                (k, op): f"({op} {r.post[k]} {r.pre[k]})"
                for k in self.changed
                for op in (">=", "<=")
            },
        )
        ctx = (*r.facts, self.invariant(r.pre), r.guard)
        post = self.frame(r.post)
        descent = {
            g: conjunction(f"(>= {g} 0)", f"(< {post(g)} {g})")
            for f in [*ranks, "0"]
            for g in (f, f"(- {f})")
        }
        z.sync()
        if not keep(z, (*ctx, r.back), descent):
            return False
        self.rows = self.step(z, ctx)
        facts = self.complete()
        r.contract.general.extend(facts)
        r.contract.counts = self.counts
        return True


def project(r, c, live, z):
    fixed = c.references([r.guard])
    caps = ['0', '1', 'n', '(* 2 n)']
    caps.extend(r.initial[k] for k in r.pre if r.pre[k] == r.post[k] and r.pre[k] in fixed)
    caps = list(dict.fromkeys(caps))
    ctx = (*r.facts, r.guard)
    changes = {}
    limits = {}
    outputs = {}
    for k, out in r.outputs.items():
        if out not in live:
            continue
        pre, post, first = r.pre[k], r.post[k], r.initial[k]
        for up in (True, False):
            op = '>=' if up else '<='
            changes[k, up] = f"({op} {post} {pre})"
            for cap in caps:
                # x' >= min(x,b) or x' <= max(x,b), for invariant b.
                limits[k, up, cap] = f"(or ({op} {post} {pre}) ({op} {post} {cap}))"
                bound = ite(f"({op} {first} {cap})", cap, first)
                outputs[k, up, cap] = f"({op} {out} {bound})"
    monotone = keep(z, ctx, changes)
    limited = keep(z, ctx, {a: b for a, b in limits.items() if a[:2] not in monotone})
    facts = [outputs[a] for a in limited]
    # Retain a sign across e.g. repeated scaling. Do not infer it on
    # executions whose initial value had the opposite sign.
    signs = {}
    lower = {}
    for k, out in r.outputs.items():
        if out not in live or (k, True) in monotone:
            continue
        for v in ('0', '1'):
            signs[k, v] = f"(=> (>= {r.pre[k]} {v}) (>= {r.post[k]} {v}))"
            lower[k, v] = f"(=> (>= {r.initial[k]} {v}) (>= {out} {v}))"
    facts.extend(lower[a] for a in keep(z, ctx, signs))
    # An output may grow in lockstep with a local induction variable.
    # A nonincreasing x-y gives x_exit <= x_entry + (y_exit-y_entry).
    clocks = [k for k in r.pre if r.pre[k] in fixed and r.pre[k] != r.post[k]]
    pairs = keep(
        z,
        ctx,
        {
            (x, y): f"(<= (- {r.post[x]} {r.pre[x]}) (- {r.post[y]} {r.pre[y]}))"
            for x, out in r.outputs.items()
            if out in live and (x, False) not in monotone
            for y in clocks
            if y != x
        },
    )
    ceilings = keep(z, ctx, {(y, b): f"(<= {r.post[y]} {b})" for _, y in pairs for b in caps})
    for x, y in pairs:
        for clock, b in ceilings:
            if clock != y:
                continue
            extra = ite(f"(> {b} {r.initial[y]})", f"(- {b} {r.initial[y]})", "0")
            facts.append(f"(<= {r.outputs[x]} (+ {r.initial[x]} {extra}))")
    steps = {}
    for k, up in monotone:
        op = '>=' if up else '<='
        facts.append(f"({op} {r.outputs[k]} {r.initial[k]})")
        steps[k, up] = f"(distinct {r.pre[k]} {r.post[k]})"
    strict = keep(z, ctx, steps)
    returning = keep(z, (*ctx, r.back), {a: b for a, b in steps.items() if a not in strict})
    weights = []
    for k, up in [*strict, *returning]:
        a, b = r.outputs[k], r.initial[k]
        diff = f"(- {a} {b})" if up else f"(- {b} {a})"
        if (k, up) not in strict:
            diff = f"(+ 1 {diff})"
        weights.append((diff, "displacement of " + c.names[k]))
    # Transfer relative displacement, even when one update changes the
    # counter by two or more units. Both endpoints are observable here.
    with_clock = [k for k in clocks if k in r.outputs and r.outputs[k] in live]
    related = keep(
        z,
        ctx,
        {
            (x, y, a): f"(<= (* {a} (- {r.post[x]} {r.pre[x]})) (- {r.post[y]} {r.pre[y]}))"
            for x, out in r.outputs.items()
            if out in live
            for y in with_clock
            if x != y
            for a in (1, 2)
        },
    )
    for x, y, a in related:
        facts.append(
            f"(<= (* {a} (- {r.outputs[x]} {r.initial[x]})) (- {r.outputs[y]} {r.initial[y]}))"
        )
    return facts, weights
