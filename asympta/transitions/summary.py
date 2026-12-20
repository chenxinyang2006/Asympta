"""Bottom-up projection onto the state, result and event counts visible to a caller."""

from ..core.dependencies import control_symbols
from ..core.smt import Inconclusive, RegionSolver
from .frames import summarize_call
from .loops import LoopRelation, project


def prepare(model, deadline, stats):
    """Publish a contract once, guarded by the actual activation at each use.

    Static projections are valid for arbitrary inputs. Local improvements
    proved later are only available in their original enclosing context.
    """
    c = model.c
    live = control_symbols(model)
    for r in reversed(model.regions):
        if r.invalid or r.lost_control:
            continue
        reads = not live.isdisjoint(r.outputs.values())
        needs_exit = reads or r.requested_counts or r.exit_return in live or r.exit_value in live
        if r.kind == 'loop' and not needs_exit:
            continue
        try:
            with RegionSolver(deadline, c, r) as z:
                if r.kind == 'rec':
                    summarize_call(z, r, c, live, stats)
                else:
                    if reads and not r.test_writes:
                        facts, weights = project(r, c, live, z)
                        r.contract.general.extend(facts)
                        r.contract.weights.extend(weights)
                        stats['loop_summaries'] += bool(facts)
                    if not r.is_range:
                        stats['summary_candidates'] += 1
                        relation = LoopRelation(r, c)
                        if relation.prepare(z):
                            r.contract.relation = relation
                            r.contract.finite = True
                            stats['counted_loops'] += 1
                        else:
                            stats['no_rank'] += 1
                stats['summary_checks'] += z.checks
        except Inconclusive:
            stats['summary_inconclusive'] += 1
    return live
