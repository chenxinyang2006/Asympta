"""Close values, counts and accumulated observables over a common relation."""

from __future__ import annotations

from dataclasses import dataclass

from ..bounds.orders import ONE, ZERO, Order, product, total
from ..core.ir import FALSE, TRUE, absolute, ite, neg
from ..core.smt import inductive, keep
from ..invariants.header import expr, normalized
from .loops import LoopRelation, difference


def step_bounds(p, queries, changes, posts, split):
    """Return (variable, base case, order) for arbitrary prefixes.

    For a mixture of increments and assignments, pick the last step with
    |post| <= B. Before it, nothing needs charging. After it all changes
    contribute to the suffix displacement. With no such step, start at x0.
    The envelope B may vary across visits but has a uniform order.
    """
    sizes = p.sizes.ranges((), queries)
    for (k, delta), order in sizes.items():
        if delta:
            order = p.accumulate(queries[k, True], order, changes[k], split)
        yield k, "displacements" if delta else "replacements", order

    if not split:
        return
    missing = [k for k in changes if (k, True) not in sizes and (k, False) not in sizes]
    if not missing:
        return
    for level, cap in p.sizes.ceilings(p.sizes.basis()):
        tails = {k: ite(f"(> {absolute(posts[k])} {cap})", queries[k, True], "0") for k in missing}
        for k, order in p.sizes.ranges((), tails).items():
            charge = p.accumulate(tails[k], order, f"(distinct {tails[k]} 0)", split)
            if charge is not None:
                yield k, "suffixes", total(level, charge)
                missing.remove(k)
        if not missing:
            return


@dataclass
class Charge:
    """One signed change, bounded by a rate times any one covering event count."""

    delta: str
    rate: Order
    counts: dict[str, tuple[str, Order]]


class Closure:
    """Only publish proved implications. Counts never seed their own proof."""

    def __init__(self, p, live, stats):
        self.p, self.r, self.stats = p, p.r, stats
        r = p.r
        self.live = live
        self.sizes = {}
        self.signs = set()
        self.terminal_sizes = {}
        self.terms = {}
        self.forms = {((k, 1),): None for k in r.pre if r.pre[k] != r.post[k] and r.pre[k] in live}
        self.output = {k for k, v in r.outputs.items() if v in live and k not in r.failed}
        rel = self.rel = r.contract.relation or LoopRelation(r, p.c)
        if not r.contract.relation:
            rel.rows = rel.step(p.z, ())
        if rel.rows:
            self.install(rel.rows)
        self.last_epoch = -1

    def install(self, rows):
        p, rel, r = self.p, self.rel, self.r
        d = len(rel.changed)
        offset = d + len(rel.events) + 1
        added = []
        for row in rows:
            for keys, coefficients in (
                (rel.changed, row[1 : 1 + d]),
                (rel.keys, row[offset : offset + len(rel.keys)]),
            ):
                g = normalized(keys, coefficients)
                if g and any(r.pre[k] in self.live for k, _ in g):
                    self.forms[g] = None
                    added.extend(p.coords.extend(g, p.c.names))
            sums = normalized(rel.keys, row[offset : offset + len(rel.keys)])
            if sums and sums not in self.terms:
                self.terms[sums] = expr(sums, r.pre)
                self.stats['summed_combinations'] += int(len(sums) > 1)
        self.stats['projected_coordinates'] += len(added) // 2
        if rel.head:
            p.strengthen(rel.head.identities(rows), at_header=True)
        else:
            rel.head = rel.prefix(r.pre)
            p.strengthen(rel.head.facts, at_header=True)
        # Nonnegativity of a centered coordinate holds at entry. Validate
        # preservation simultaneously without assuming any future step.
        if added:
            inv = inductive(
                p.z,
                (),
                dict.fromkeys(added, TRUE),
                {f: f"(>= {p.x[f]} 0)" for f in added},
                [(r.back, {f: f"(>= {p.y[f]} 0)" for f in added})],
            )
            if inv:
                p.strengthen(list(inv.values()), at_header=True)

    def refine_step(self):
        """Revisit header inequalities and affine identities after a child summary."""
        p, r, rel = self.p, self.r, self.rel
        # A child can reveal preservation even without a new affine equality.
        # Recheck entry-relative bounds for both signs of each coordinate.
        # They hold by equality at entry. Only returning steps reach a new
        # header, so none of these inequalities is assumed at the exit.
        candidates = {
            f: f"(>= {p.x[f]} {p.init[f]})" for f in p.forms if p.x[f] != p.y[f]
        }
        known = set(p.header)
        pending = {f: fact for f, fact in candidates.items() if fact not in known}
        proved = inductive(
            p.z,
            (),
            dict.fromkeys(pending, TRUE),
            pending,
            [(r.back, {f: f"(>= {p.y[f]} {p.init[f]})" for f in pending})],
        )
        if proved:
            p.strengthen(list(proved.values()), at_header=True)
            self.stats['refined_invariants'] += len(proved)
        rows = [v for v in rel.step(p.z, ()) if v not in rel.rows]
        if not rows:
            return
        rel.rows.extend(rows)
        self.install(rows)
        if rel.exit:
            self.r.contract.local.extend(rel.exit.identities(rows))
        self.stats['refined_rows'] += len(rows)

    def materialize_exit(self):
        """A local growth proof can certify a loop that had no global rank."""
        rel, r = self.rel, self.r
        if rel.exit or r.kind != 'loop' or self.p.whole[0] is None:
            return
        if r.is_range or r.lost_control:
            return
        if not (r.requested_counts or r.exit_return or set(r.outputs.values()) & self.live):
            return
        r.contract.local.extend(rel.complete())
        r.contract.counts = rel.counts
        r.contract.finite = True
        self.stats['local_exits'] += 1
        if rel.head:
            r.contract.local.extend(self.sum_facts(rel.exit, self.signs, self.sizes))

    def sum_facts(self, prefix, signs, bounds):
        def term(g):
            if g == TRUE:
                return prefix.steps
            return prefix.hits[g] if isinstance(g, str) else expr(g, prefix.sums)

        result = [f"({op} {term(g)} 0)" for g, op in sorted(signs)]
        for g, order in bounds.items():
            cap = self.p.sizes.witness(order) if order != ZERO else '0'
            result.append(f"(<= {absolute(term(g))} {cap})")
        return result

    def exportable(self, form):
        return all(k in self.r.outputs and k not in self.r.failed for k, _ in form)

    def sums(self):
        """If C*X is bounded, bound C*S directly, even when X is unbounded."""
        p, rel = self.p, self.rel
        if not rel.head:
            return []
        signs = keep(
            p.z,
            (self.r.back,),
            {
                (g, op): f"({op} {v} 0)"
                for g, v in self.terms.items()
                for op in ('<=', '>=')
                if (g, op) not in self.signs
            },
        )
        self.signs.update(signs)
        rates = p.sizes.ranges((self.r.back,), self.terms)
        bounds = {g: product(order, p.whole[0]) for g, order in rates.items()}
        bounds.update({e: p.bound(e)[0] for e in rel.head.hits})
        bounds[TRUE] = p.whole[0]
        improved = {g: t for g, t in bounds.items() if p.unit.improve(self.sizes, g, t)}
        if rel.exit:
            self.r.contract.local.extend(self.sum_facts(rel.exit, signs, improved))
        self.stats['sum_bounds'] += len(improved)
        return self.sum_facts(rel.head, signs, improved)

    def publish(self, g, kind, order, facts):
        p, r = self.p, self.r
        if not p.unit.improve(p.prefix, (g, kind), order):
            return
        cap = p.sizes.witness(order) if order != ZERO else '0'
        start = expr(g, r.initial)

        def bound(state):
            value = expr(g, state)
            moved = f"(<= {absolute(difference(value, start))} {cap})"
            if kind in ('displacements', 'weighted'):
                return moved
            base = f"(= {value} {start})" if kind == 'replacements' else moved
            return f"(or {base} (<= {absolute(value)} {cap}))"

        facts.append(bound(r.pre))
        if self.exportable(g):
            r.contract.local.append(bound(r.outputs))
        self.stats[kind] += 1

    def scalar(self):
        p, r = self.p, self.r
        facts = []
        posts = {g: expr(g, r.post) for g in self.forms}
        changes = {g: f"(distinct {v} {expr(g, r.pre)})" for g, v in posts.items()}
        split = any(e.enabled != TRUE for e in r.events)
        queries = {}
        for g, v in posts.items():
            queries[g, True] = difference(v, expr(g, r.pre))
            queries[g, False] = ite(changes[g], v, "0")
        for g, kind, order in step_bounds(p, queries, changes, posts, split):
            self.publish(g, kind, order, facts)
        return facts

    def terminal(self):
        """The exceptional step occurs once. It need not satisfy a back-edge identity."""
        p, r, rel = self.p, self.r, self.rel
        if r.back == TRUE or not rel.terminal:
            return
        state, _, exiting = rel.terminal
        changes = {
            g: difference(expr(g, r.post), expr(g, r.pre)) for g in self.forms if self.exportable(g)
        }
        terminal = p.sizes.ranges((neg(r.back),), changes)
        for g, order in terminal.items():
            if not p.unit.improve(self.terminal_sizes, g, order):
                continue
            cap = p.sizes.witness(order)
            diff = difference(expr(g, r.outputs), expr(g, state))
            r.contract.local.append(f"(=> {exiting} (<= {absolute(diff)} {cap}))")
            self.stats['terminal_bounds'] += 1

    def charges(self):
        """Expose per-change rates with every event proved to cover the change."""
        p, r = self.p, self.r
        if not r.contract.counts or r.parent.kind != 'loop' or r.at_test:
            return
        changes = {
            g: difference(expr(g, r.post), expr(g, r.pre)) for g in self.forms if self.exportable(g)
        }
        rates = p.sizes.ranges((), changes)
        guards = [e for e in r.contract.counts if e not in (TRUE, FALSE)]
        cover = keep(
            p.z, (), {(g, e): f"(=> (distinct {changes[g]} 0) {e})" for g in rates for e in guards}
        )
        for g, rate in rates.items():
            counts = {
                e: (r.contract.counts[e], p.bound(e)[0])
                for e in [TRUE, *guards]
                if e == TRUE or (g, e) in cover
            }
            delta = difference(expr(g, r.outputs), expr(g, r.initial))
            r.contract.charges[g] = Charge(delta, rate, counts)

    def weighted(self):
        """Separate the signed change made by children from all remaining updates.

        The residual is checked in the actual guarded parent transition. A reset
        can undo or replenish a child's progress, so skipping this check is unsafe.
        """
        p, r = self.p, self.r
        parts = {}
        for child in r.children:
            for g, charge in child.contract.charges.items():
                if all(k in r.pre for k, _ in g):
                    parts.setdefault(g, []).append((child, charge))
        residuals = {}
        for g, terms in parts.items():
            value = difference(expr(g, r.post), expr(g, r.pre))
            for child, charge in terms:
                value = difference(value, ite(child.enter, charge.delta, "0"))
            residuals[g] = value
        if not residuals:
            return []
        exact = keep(p.z, (), {g: f"(= {d} 0)" for g, d in residuals.items()})
        rates = p.sizes.ranges((), {g: d for g, d in residuals.items() if g not in exact})
        facts = []
        for g, terms in parts.items():
            if g in exact:
                cost = ZERO
            elif g in rates:
                d = residuals[g]
                cost = p.accumulate(d, rates[g], f"(distinct {d} 0)", True)
            else:
                continue
            for child, charge in terms:
                hits = p.pay_counts(child.enter, dict(charge.counts.values()))
                for event in charge.counts:
                    summed = p.pay_child(child, event)
                    if p.unit.better(summed.order, hits[0]):
                        hits = summed.order, summed.reason
                cost = total(cost, product(hits[0], charge.rate))
            self.publish(g, 'weighted', cost, facts)
        return facts

    def run(self):
        p, r, rel = self.p, self.r, self.rel
        if self.last_epoch == p.epoch:
            return
        if self.last_epoch >= 0:
            self.refine_step()
        for _ in range(12):
            if p.epoch:
                p.reconsider()
            if rel.head:
                before = p.sizes.ranges((), {0: rel.head.steps}).get(0)
                cost = total(ONE, before)
                if p.unit.better(cost, p.whole[0]):
                    p.whole = p.memo[TRUE] = cost, 'prefix projection of completed steps'
                    self.stats['projected_counts'] += 1
            facts = self.scalar() + self.weighted() + self.sums()
            self.stats['closure_rounds'] += 1
            if not facts:
                break
            p.strengthen(facts, at_header=True)
        else:
            self.stats['closure_limit'] += 1
        self.last_epoch = p.epoch
        self.materialize_exit()
        if not self.output:
            return
        self.terminal()
        self.charges()
        directions = keep(
            p.z,
            (),
            {
                (k, op): f"({op} {r.post[k]} {r.initial[k]})"
                for k in r.outputs
                if k in self.output
                for op in ("<=", ">=")
            },
        )
        for k, op in directions:
            fact = f"({op} {r.outputs[k]} {r.initial[k]})"
            if fact not in r.contract.local:
                r.contract.local.append(fact)


def loop_sizes(p, live, stats):
    if p.closure is None:
        p.closure = Closure(p, live, stats)
    p.closure.run()
