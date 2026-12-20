"""Search for progress that is preserved on all returning paths, even missed visits."""

from dataclasses import replace

from ..bounds.orders import ONE, UNKNOWN, N, product, total, within
from ..bounds.size import Sizes
from ..core.ir import TRUE, absolute, ite, positive_part
from ..core.smt import Inconclusive, keep
from ..invariants.header import Coordinates, expr, header
from .growth import Growth
from .resets import refine
from .series import Payment, sum_costs


class Progress:
    def __init__(self, r, c, solver, context, unit, stats, *, resets=True):
        self.r, self.z, self.unit, self.c = r, solver, unit, c
        self.stats = stats
        self.active = True
        self.enable_resets = resets
        self.coords = d = Coordinates(c, r)
        self.forms, self.x, self.y = d.progress, d.x, d.y
        self.init, self.inc = d.init, d.inc
        self.header = header(solver, r, d, context)
        self.context = (*self.header, r.guard)
        self.z.send("(assert (and true " + " ".join(self.context) + "))")
        self.directions()
        # Sample input expressions only to propose fixed scales. Any opaque
        # value outside the entry state remains independent in this replay.
        subst = {x: x for x in c.references(r.initial.values())}
        subst.update({r.pre[k]: v for k, v in r.initial.items()})
        self.at_entry = c.frame(subst, c.bind, c.fresh)
        self.prefix, self.memo, self.queries = {}, {}, {}
        self.weights, self.whole = [], None
        self.closure = None
        self.epoch = 0
        self.proofs = {}
        self.payments = {}
        self.event_totals = {}
        uses = [*self.context, *(e.enabled for e in r.events)]
        for k, v in r.pre.items():
            if v in c.control:
                uses.extend((r.initial[k], r.post[k]))
        self.sizes = Sizes(c, solver, unit, (), uses)

    def resume(self, solver, incoming):
        """Reopen the same activation in a stronger caller context.

        Prove initiation before restoring any local step facts. The solver
        is fresh, but prefix witnesses and previously proved orders persist.
        """
        known = set(self.header)
        delta = [f for f in incoming if f not in known]
        if not solver.refuted(self.header, delta):
            return False
        facts = header(solver, self.r, self.coords, incoming)
        self.z = self.sizes.z = solver
        solver.send("(assert (and true " + " ".join(self.context) + "))")
        self.strengthen([f for f in facts if f not in known], at_header=True)
        return True

    def accept_child(self, child, facts, revisited):
        """A tighter child rate can change weighted closure without a new exit fact."""
        known = set(self.context)
        added = [f for f in facts if f not in known]
        if revisited:
            self.payments.clear()
        if added:
            self.strengthen(added)
        elif child.contract.charges:
            self.epoch += 1

    def loop_bound(self):
        self.bound(TRUE)
        if self.r.range_length:
            length = positive_part(self.r.range_length)
            cost = self.sizes.ranges((), {"length": length}).get("length")
            if self.unit.better(cost, self.whole[0]):
                self.whole = self.memo[TRUE] = cost, "finite range"
            self.weights.append((length, "range size"))
        return self.whole[0]

    def directions(self):
        varying = [f for f in self.forms if self.x[f] != self.y[f]]
        mono = keep(self.z, [self.r.next_body], {f: f"(>= {self.inc[f]} 0)" for f in varying})
        stable = keep(self.z, [self.r.next_body], {f: f"(= {self.inc[f]} 0)" for f in mono})
        self.monotone = list(mono)
        self.possible = [f for f in mono if f not in stable]

    def strengthen(self, facts, *, at_header=False):
        """Publish prefix invariants or facts about this body execution only."""
        self.sizes.strengthen(facts)
        self.epoch += 1
        self.context = (*self.context, *facts)
        if at_header:
            self.header = (*self.header, *facts)

    def reconsider(self):
        self.directions()
        self.queries.clear()
        self.payments.clear()
        self.memo.clear()
        self.loop_bound()
        self.weights = list(dict.fromkeys(self.weights))

    def label(self, f):
        return self.coords.label(f)

    def count(self, enabled):
        if enabled not in self.queries:
            growth = Growth(self.r, enabled, self.unit)
            growth.prove(self)
            self.queries[enabled] = growth
        return self.queries[enabled]

    def bound(self, enabled):
        if enabled in self.memo:
            return self.memo[enabled]
        for other, ans in self.memo.items():
            if not self.z.refuted((), [f"(= {enabled} {other})"]):
                self.memo[enabled] = ans
                if other in self.queries:
                    # Equivalence here includes every hit and its continuation.
                    self.queries[enabled] = replace(self.queries[other], event=enabled)
                return ans
        growth = self.count(enabled)
        cost, why, caps = growth.order, growth.reason, growth.caps
        if self.whole and self.unit.better(self.whole[0], cost):
            cost, why = self.whole
        if self.enable_resets and cost in (N, UNKNOWN) and enabled != TRUE:
            # The segmented payment lemma assumes a linear global budget.
            segment = refine(self, enabled, {k: v for k, v in caps.items() if within(v, N)})
            if segment and self.unit.better(segment[0], cost):
                cost, proof = segment
                why = 'segments ' + ', '.join(f'{k}={v}' for k, v in proof.items() if v)
        previous = self.proofs.get(enabled)
        if previous and self.unit.better(previous[0], cost):
            cost, why = previous
        self.proofs[enabled] = cost, why
        if enabled == TRUE:
            self.whole = cost, why
        self.memo[enabled] = cost, why
        return cost, why

    def accumulate(self, delta, order, changes, split):
        """A change in value is a nonnegative cost, payable like a child loop."""
        coarse = self.sizes.accumulate(delta, order, changes, self.bound, split)
        if order == ONE or (coarse is not None and within(coarse, order)):
            return coarse
        paid = self.pay(changes, [(absolute(delta), "absolute change")], (), {0: order})
        return paid.order if self.unit.better(paid.order, coarse) else coarse

    def pay(self, enabled, weights, bounds, limits=None, peak=None, export=False):
        """Sum nonnegative costs on visits, allowing the last visit to overshoot."""
        if not weights and not bounds:
            return Payment()
        hit = (enabled,)
        growth = self.count(enabled)
        caps = growth.caps
        if limits is None:
            limits = self.sizes.ranges(hit, {i: w for i, (w, _) in enumerate(weights)})
        claims = {
            (i, f): f"(>= (* 64 {self.inc[f]}) {weights[i][0]})"
            for i in limits for f in self.possible
        }
        paying = keep(self.z, (*hit, self.r.next_body), claims)
        for cap in limits.values():
            if self.unit.better(cap, peak):
                peak = cap
        best = Payment()
        for i, f in paying:
            if f in caps:
                best.offer(self.unit, total(limits[i], caps[f]), "sum paid by " + self.label(f))
        # Only the span between the first and last positive charge matters.
        # Monotonicity still covers *all* intervening steps. Pay the last
        # charge separately, since the last step can overshoot or exit.
        for i, limit in limits.items():
            if not self.unit.better(limit, best.order):
                continue
            forms = {f: self.x[f] for j, f in paying if j == i}
            positive = (*hit, f"(> {weights[i][0]} 0)")
            try:
                spans = self.sizes.ranges(positive, forms)
            except Inconclusive:
                self.stats['event_inconclusive'] += 1
                continue
            for f, cap in spans.items():
                best.offer(self.unit, total(limit, cap), "positive charges paid by " + self.label(f))
        try:
            sum_costs(self, growth, weights, bounds, peak, export, best)
        except Inconclusive:
            self.stats['series_inconclusive'] += 1
        return best

    def pay_child(self, child, event=TRUE, nested=()):
        """Direct sites are covered by the whole body and by their own hit.

        A descendant can execute many times in one body. Only an explicit
        bound on its total across that activation is portable.
        """
        key = child, event, nested
        if key not in self.payments:
            self.z.sync()
            if nested:
                best = self.pay(child.enter, (), nested, export=True)
            else:
                growth = child.contract.growth.get(event)
                bounds = growth.bounds if growth else ()
                weights = child.contract.weights if event == TRUE else ()
                peak = growth.order if growth else None
                best = self.pay(child.enter, weights, bounds, peak=peak, export=True)
                if event != TRUE:
                    whole = self.pay_child(child)
                    best.offer(self.unit, whole.order, whole.reason)
                    best.bounds = tuple(dict.fromkeys((*whole.bounds, *best.bounds)))
            self.payments[key] = best
        return self.payments[key]

    def project_count(self, guard, weight, count=None):
        """Sum a guarded cost across a whole activation for the next caller.

        The step costs one for a direct hit, or the actual count in a child.
        Unlike pay(), no final overshoot is allowed here: check every body
        including breaks, and exclude writes in a failed pre-test.
        """
        r = self.r
        if not self.active or not r.parent or r.parent.kind != 'loop' or r.at_test:
            return count
        if not r.contract.finite and self.whole[0] is None:
            return count
        key = guard, weight, count
        # Reprove costs after a refinement, keeping the very same event
        # counter. A fresh symbol on every sweep would prevent convergence.
        epoch, count = self.event_totals.get(key, (-1, count))
        if epoch != self.epoch:
            try:
                count = self._project_count(guard, weight, count)
            except Inconclusive:
                self.stats['event_inconclusive'] += 1
            self.event_totals[key] = self.epoch, count
        return count

    def _project_count(self, guard, weight, count):
        r, refs = self.r, self.coords.refs
        outputs = {
            i: r.outputs[k] for i, k in enumerate(refs) if k in r.outputs and k not in r.failed
        }
        step = ite(guard, weight, '0')
        claims = {
            f: f"(>= {self.inc[f]} {step})"
            for f in self.possible
            if all(i in outputs for i, _ in f)
        }
        paying = keep(self.z, (), claims)
        if not paying:
            return count
        # Positive total implies at least one positive step. At that step
        # each paying coordinate is >= its entry value, even after skips.
        caps = self.sizes.ranges(
            (guard, f"(> {weight} 0)"), {f: positive_part(self.x[f]) for f in paying}
        )
        if count is None:
            # A fresh symbol represents the actual sum, not its upper bound.
            # All exported inequalities must hold for that same sum.
            count = self.c.fresh()
            r.contract.local.append(f"(>= {count} 0)")
        for f in paying:
            start, end = self.init[f], expr(f, outputs)
            r.contract.local.append(f"(<= {count} (- {end} {start}))")
            if f in caps:
                cap = self.sizes.witness(caps[f])
                r.contract.local.append(f"(=> (> {count} 0) (<= {start} {cap}))")
        return count

    def pay_counts(self, guard, counts):
        """All supplied counters cover the same actual event, including its last hit."""
        key = guard, tuple(counts.items())
        if key in self.payments:
            return self.payments[key]
        times, reason = self.bound(guard)
        best = None, reason
        weights, limits = [], {}
        for count, peak in counts.items():
            coarse = product(times, peak)
            if self.unit.better(coarse, best[0]):
                best = coarse, 'activations times hits'
            if peak is not None:
                limits[len(weights)] = peak
            weights.append((count, 'event count'))
        known = self.sizes.ranges((guard,), {i: v for i, (v, _) in enumerate(weights)})
        for i, order in known.items():
            self.unit.improve(limits, i, order)
        paid = self.pay(guard, weights, (), limits)
        self.payments[key] = (
            (paid.order, paid.reason) if self.unit.better(paid.order, best[0]) else best
        )
        return self.payments[key]
