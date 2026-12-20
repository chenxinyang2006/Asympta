"""Compose local execution counts. A call site contributes once per dynamic invocation."""

from __future__ import annotations

import time
from collections import Counter, defaultdict
from dataclasses import dataclass

from .bounds.orders import ONE, ZERO, Order, Scope, label, product, total
from .bounds.size import return_size
from .core.dependencies import sources
from .core.ir import FALSE, TRUE, Site, absolute, neg
from .core.smt import Inconclusive, RegionSolver, disproved
from .frontend.clang import Program
from .frontend.lower import Model
from .transitions.closure import loop_sizes
from .transitions.frames import tighten_visits
from .transitions.growth import PowerBound
from .transitions.progress import Progress
from .transitions.recurrence import Tree, chain_view, solve_tree
from .transitions.summary import prepare


@dataclass
class Result:
    site: Site
    order: Order
    why: str
    # A site can be bounded by the child's iteration count only if it occurs at
    # most once per iteration. A final failed condition may need one extra test.
    iteration_guard: str | None = None
    return_frame: tuple | None = None
    bounds: tuple[PowerBound, ...] = ()
    # Symbolic total for this site during one completed activation.
    count: str | None = None


def mark(r, order, reason):
    return [Result(site, order, reason) for site in r.sites()]


class Engine:
    def __init__(self, model, deadline, *, resets=True):
        self.model = model
        self.deadline = deadline
        self.resets = resets
        self.stats = Counter()
        self.attempted = set()
        self.loops = {}
        self.results = {}

    def run(self):
        self.live = prepare(self.model, self.deadline, self.stats)
        return self.region(self.model.root, ('(>= n 1)',), Scope('n'))

    def region(self, r, incoming, unit):
        ctx = (*incoming, r.enter)
        if r.invalid:
            return mark(r, None, r.invalid)
        if r.enter == FALSE:
            return mark(r, ZERO, "inactive region")
        if r.kind == 'entry':
            return self.body(r, ctx, unit)[0]
        progress = self.loops.get(r)
        solved = progress is not None and progress.whole[0] is not None
        self.stats['region_attempts'] += 1
        try:
            with RegionSolver(self.deadline, self.model.c, r) as z:
                self.attempted.update(ev.site for ev in r.events)
                if r.enter != TRUE and disproved(z, ctx):
                    return mark(r, ZERO, "unreachable activation")
                if r.kind == 'rec':
                    results = self.recursive(z, r, ctx, unit)
                    self.stats['checks'] += z.checks
                    return results
                if progress:
                    if not progress.resume(z, ctx):
                        self.stats['checks'] += z.checks
                        return self.results[r]
                    self.stats['loop_revisits'] += 1
                else:
                    progress = Progress(
                        r, self.model.c, z, ctx, unit, self.stats, resets=self.resets
                    )
                    progress.loop_bound()
                try:
                    loop_sizes(progress, self.live, self.stats)
                except Inconclusive:
                    self.stats['size_inconclusive'] += 1
                    progress.active = False
                out, _ = self.body(r, progress.context, unit, progress)
                r.contract.finite |= progress.whole[0] is not None
                if r.parent.kind == 'loop':
                    self.loops[r] = progress
                self.stats['loop_solved'] += int(not solved and progress.whole[0] is not None)
                r.contract.local = list(dict.fromkeys(r.contract.local))
                self.stats['checks'] += z.checks
                r.contract.weights = list(dict.fromkeys(r.contract.weights + progress.weights))
                r.contract.growth = {
                    g: progress.queries[g]
                    for g in {TRUE, *(e.enabled for e in r.events), *r.contract.counts}
                    if g in progress.queries
                }
                return out
        except Inconclusive as ex:
            self.stats['inconclusive'] += 1
            if r in self.loops:
                progress.active = False
                return self.results[r]
            return mark(r, None, str(ex))

    def chain(self, view, ctx, unit, visits):
        """Use exactly the loop closure on the unique-child descent path."""
        c = self.model.c
        with RegionSolver(self.deadline, c, view) as z:
            chain = Progress(view, c, z, ctx, unit, self.stats, resets=self.resets)
            chain.loop_bound()
            loop_sizes(chain, self.live, self.stats)
            edges, why = chain.bound(view.back)
            candidates = [chain.whole, (total(ONE, edges), 'one root + ' + why)]
            for proof in candidates:
                if unit.better(proof[0], visits[TRUE][0]):
                    visits[TRUE] = proof
            chain.whole = chain.memo[TRUE] = visits[TRUE]
            for guard in dict.fromkeys(
                [*(e.enabled for e in view.events), *(q.enter for q in view.children)]
            ):
                ans = chain.bound(guard)
                if unit.better(ans[0], visits.get(guard, visits[TRUE])[0]):
                    visits[guard] = ans
            self.stats['checks'] += z.checks
            self.stats['call_chains'] += 1
            return chain.context

    def recursive(self, z, r, ctx, unit):
        c = self.model.c
        ctx, tree = solve_tree(z, r, (*ctx, *r.facts), unit, c)
        visits = tree.visits(z, r) if tree else {TRUE: (None, "unresolved frame count")}
        view = chain_view(z, r, ctx, tree)
        if view:
            try:
                ctx = self.chain(view, ctx, unit, visits)
            except Inconclusive:
                self.stats['chain_inconclusive'] += 1
        z.sync()
        if tree or visits[TRUE][0] is not None:
            tighten_visits(z, r, ctx, unit, visits, c)
        frames = visits[TRUE][0]
        if frames is None:
            # Equations about finite return trees cannot establish termination.
            r.contract.counts = {}
            return mark(r, None, "unresolved recursive measure")
        r.contract.finite = True
        if r.contract.returns:
            child_contracts, post = r.contract.returns
            ctx = (*ctx, *child_contracts)
            r.contract.local.append(post)
        if tree and tree.identity:
            tree.frames = frames
        for g, proof in visits.items():
            if unit.better(frames, proof[0]):
                visits[g] = visits[TRUE]
        if not tree:
            # Caller-relative bounds stay fixed on the chain. In particular
            # a fixed parameter does not contract with the remaining depth.
            tree = Tree(1, 1, unit, ctx, neg(view.back), identity=True, frames=frames)
        bound = None
        eligible = r.return_expr and not any(e.loops for e in r.edges)
        # A later loop in this frame can use a child result. Prove the
        # subtree bound first, before assuming anything about that result.
        if eligible and r.children and any(e.result in self.live for e in r.edges):
            try:
                bound = return_size(z, r, c, ctx, tree)
            except Inconclusive:
                self.stats['return_inconclusive'] += 1
                eligible = False
            if bound is not None:
                cap = c.magnitude(tree.unit, bound)
                ctx = (
                    *ctx,
                    *(f"(=> {e.enabled} (<= {absolute(e.result)} {cap}))" for e in r.edges),
                )
                self.stats['subtree_sizes'] += 1
        results, complete = self.body(r, ctx, tree.unit, tree=tree, visits=visits)
        if eligible and r.call_result in self.live:
            if bound is None:
                try:
                    bound = return_size(z, r, c, complete, tree)
                except Inconclusive:
                    self.stats['return_inconclusive'] += 1
            caller_bound = tree.to_caller(bound)
            if view and not tree.identity and unit.better(frames, tree.compose(ONE)):
                try:
                    uniform = Tree(1, 1, unit, ctx, tree.leaf, identity=True, frames=frames)
                    direct = return_size(z, r, c, complete, uniform)
                    if unit.better(direct, caller_bound):
                        caller_bound = direct
                except Inconclusive:
                    self.stats['return_inconclusive'] += 1
            if caller_bound is not None:
                cap = c.magnitude(unit, caller_bound)
                r.contract.local.append(f"(<= {absolute(r.call_result)} {cap})")
                self.stats['return_sizes'] += 1
        self.stats['rec_solved'] += 1
        return results

    def children(self, r, ctx, unit, p, estimate):
        """Close parent/child feedback while preserving source-order visibility."""
        for _ in range(12):
            # Never replay p.context here: its step solver knows later exits.
            # Only inductive facts flow back to the beginning of the body.
            if p:
                start_header = p.header
                ctx = (*start_header, r.guard)
            children = []
            for child in r.children:
                if not child.at_test and estimate(child.enter)[0] == ZERO:
                    children.append((child, mark(child, ZERO, "inactive")))
                    continue
                start = p.header if child.at_test else ctx
                old = self.results.get(child)
                prior = self.loops.get(child)
                if old is None or (
                    prior and p.active and prior.active and not set(start).issubset(prior.header)
                ):
                    inner = self.region(child, start, unit)
                    if p:
                        self.results[child] = inner
                else:
                    inner = old
                children.append((child, inner))

                known = child.guarded(child.contract.general)
                facts = list(child.contract.local)
                if child.final_fact and child.contract.finite:
                    facts.append(child.final_fact)
                scoped = child.guarded(facts)
                ctx = (*ctx, *known, *scoped)
                if not p or not p.active or inner is old:
                    continue
                if old is None:
                    # Also loaded by RegionSolver as static step facts.
                    p.context = (*p.context, *known)
                before = len(p.header)
                try:
                    p.accept_child(child, scoped, old is not None)
                    loop_sizes(p, self.live, self.stats)
                except Inconclusive:
                    self.stats['size_inconclusive'] += 1
                    p.active = False
                ctx = (*ctx, *p.header[before:])
            if not p or not p.active or len(p.header) == len(start_header):
                break
        else:
            self.stats['feedback_limit'] += 1
        return children, ctx

    def body(self, r, ctx, unit, p=None, *, tree=None, visits=None):
        out = []
        out_unit = tree.caller if tree else unit

        def estimate(guard):
            if guard == FALSE:
                return ZERO, "inactive"
            if visits is not None:
                return visits.get(guard, visits[TRUE])
            if p is None:
                return ONE, "single activation"
            if p.active:
                try:
                    return p.bound(guard)
                except Inconclusive:
                    self.stats['inconclusive'] += 1
                    p.active = False
            return p.memo.get(guard, p.whole)

        children, ctx = self.children(r, ctx, unit, p, estimate)

        for ev in r.events:
            value, why = estimate(ev.enabled)
            # Recursive frames can already supply a count without loop progress.
            count = r.contract.counts.get(ev.enabled)
            if p:
                count = p.project_count(ev.enabled, '1', count)
            out.append(
                Result(ev.site, value, why, ev.enabled if p else None, ev.return_frame, count=count)
            )
            if ev.final_test:
                # A failed test costs at most one per activation. Carry it
                # independently so each ancestor can sum its own bound on
                # activations, even when the body runs zero times.
                out.append(Result(ev.site, ONE, 'final test', return_frame=ev.return_frame))

        for child, inner in children:
            times, explain = estimate(child.enter)
            if child.at_test:
                times, explain = total(ONE, times), explain + " + final test"
            if times == ZERO:
                out.extend(mark(child, ZERO, explain))
                continue

            for q in inner:
                cost = tree.accumulate(q.order, times) if tree else product(times, q.order)
                why = explain + " / " + q.why if p or tree else q.why
                bounds = ()
                if p and p.active and not child.at_test and (q.iteration_guard or q.bounds):
                    try:
                        paid = p.pay_child(child, q.iteration_guard, q.bounds)
                        if out_unit.better(paid.order, cost):
                            cost, why = paid.order, paid.reason
                        bounds = paid.bounds
                    except Inconclusive:
                        self.stats['inconclusive'] += 1
                        p.active = False
                # Even an arbitrary descendant has a per-activation peak.
                # Preserve a parameterized activation count for our caller.
                if p and not child.at_test and q.order not in (None, ZERO):
                    activations = p.queries.get(child.enter)
                    if activations:
                        bounds += tuple(b.scaled(q.order) for b in activations.bounds)
                count = None
                if (
                    p and p.active and child.contract.finite
                    and q.count is not None and not child.at_test
                ):
                    try:
                        hit = p.pay_counts(child.enter, {q.count: q.order})
                        if out_unit.better(hit[0], cost):
                            cost, why = hit[0], 'individual hit count / ' + hit[1]
                            self.stats['event_tightened'] += 1
                        count = p.project_count(child.enter, q.count)
                    except Inconclusive:
                        self.stats['event_inconclusive'] += 1
                        p.active = False
                if q.return_frame and q.return_frame[0] is r:
                    # Each activation of the enclosing function returns at most
                    # once, even from an arbitrarily deep or unbounded loop.
                    _, guard, test = q.return_frame
                    cap, proof = estimate(guard)
                    if test:
                        cap = total(ONE, cap)
                    if out_unit.better(cap, cost):
                        cost, why = cap, proof + " / one return per invocation"
                out.append(
                    Result(q.site, cost, why, return_frame=q.return_frame, bounds=bounds, count=count)
                )
        return out, ctx


def point(site, order, why, stage):
    outcome = 'unknown' if order is None else 'zero' if order == ZERO else 'regular'
    pt = {
        'column': site.column,
        'kind': site.kind,
        'order': outcome,
        'basis': 'derived' if order is not None else 'unknown',
        'bound_kind': 'rule' if order is not None else 'unknown',
        'reason': why,
        'stage': stage,
        'expression': label(order),
    }
    if outcome == 'regular':
        pt.update(a=float(order[0]), b=float(order[1]), c=None)
    return pt


def analyze(source, entry='solve', size='n', *, seconds=30.0, resets=True):
    start = time.monotonic()
    prog = Program(source)
    m = Model(prog, entry, size)
    engine = Engine(m, start + seconds, resets=resets)
    answers = defaultdict(list)
    for result in engine.run():
        answers[result.site].append(result)
    origins = sources(m)
    lines = [{'line': i + 1, 'points': []} for i in range(prog.line_count)]
    for site in sorted(set(prog.sites.values()), key=lambda x: (x.line, x.column, x.kind)):
        parts = answers.get(site, [])
        stage = 'unmodeled'
        if site in m.unsupported or not parts:
            order, why = None, m.unsupported.get(site, 'no resolved path from entry')
        else:
            order = total(*(q.order for q in parts))
            why = next(q.why for q in parts if q.order == order)
            if len(parts) > 1:
                why = f"sum of {len(parts)} contributions / " + why
            stage = 'solver' if site in engine.attempted else 'structural'
        item = point(site, order, why, stage)
        if order is None and origins.get(site):
            inputs = item['opaque_inputs'] = []
            for reason, offset in sorted(origins[site]):
                if offset >= 0:
                    line, column = prog.position(offset)
                    inputs.append({'reason': reason, 'line': line, 'column': column})
        lines[site.line - 1]['points'].append(item)
    return {
        'entry': entry,
        'size': size,
        'log_base': 2,
        'lines': lines,
        'stats': dict(
            engine.stats,
            regions=len(m.regions),
            affine_unknown=m.c.affine_unknown,
            abstractions=sorted(set().union(*(r.losses for r in [m.root, *m.regions]))),
            seconds=round(time.monotonic() - start, 5),
        ),
    }
