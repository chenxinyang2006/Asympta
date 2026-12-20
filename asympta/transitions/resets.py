"""Additional upper bounds when other branches can undo a local recurrence.

A decrease of a selected monotone form becomes a new target to bound.
Only the base engine handles these new targets. No circular proof is used.
"""

from ..bounds.orders import LOG, N, from_chain, label, segmented, within
from ..core.smt import keep


def shared_scale(a, hit, bad, charges, caps):
    """Find a geometrically growing upper bound for all payments before a loss."""
    on_loss = (bad,)
    clocks = [u for u in caps if within(caps[u], N)]
    grows = keep(
        a.z, on_loss, {u: f"(and (>= {a.x[u]} 1) (>= {a.inc[u]} {a.x[u]}))" for u in clocks}
    )
    if not grows:
        return None
    pos = keep(a.z, hit, {p: f"(>= {a.x[p]} 0)" for p in charges})
    rel = keep(a.z, on_loss, {(p, u): f"(<= {a.x[p]} (* 64 {a.x[u]}))" for p in pos for u in grows})
    if not rel:
        return None
    return min(rel, key=lambda pair: (len(pair[1]), len(pair[0]), pair))


def refine(a, enabled, caps):
    hit = (enabled,)
    active = (*hit, a.r.next_body)
    # Find forms growing by at least one whenever this event returns to the header.
    # Restrict the extra search to signed single-coordinate progress witnesses.
    proposals = {f: f"(>= {a.inc[f]} 1)" for f in a.forms if len(f) == 1 and f not in a.monotone}
    growth = keep(a.z, active, proposals)
    positive = keep(a.z, hit, {f: f"(>= {a.x[f]} 0)" for f in growth})
    limited = a.sizes.ranges(hit, {f: a.x[f] for f in positive})
    doubles = keep(a.z, active, {f: f"(>= {a.inc[f]} {a.x[f]})" for f in limited})
    candidates = []
    for f in limited:
        # With a fixed positive starting seed, doubling needs no global sum.
        # The unit-growth case requires a single payment for the whole execution.
        fast = f in doubles
        pay = None
        if not fast:
            charges = keep(a.z, active, {p: f"(>= {a.inc[p]} {a.x[f]})" for p in caps})
            if not charges:
                continue
            pay = min(charges, key=lambda v: (len(v), sum(abs(c) for _, c in v)))
        bad = f"(and {a.r.next_body} (< {a.inc[f]} 0))"
        growth = a.count(bad)
        d, proof, dcaps = growth.order, growth.path, growth.caps
        if d is None or d == N or not within(d, N):
            continue
        result = {
            "growth": a.label(f),
            "increase": "doubling" if fast else "unit",
            "decreases": label(d),
            "decrease_chain": [a.label(k) for k in proof],
            "decrease_range": label(dcaps.get(proof[-1])) if proof else None,
            "shared_payment": a.label(pay) if pay is not None else None,
        }
        if not fast and d == LOG:
            joint = shared_scale(a, hit, bad, charges, dcaps)
            if joint:
                charge, u = joint
                result["shared_payment"] = a.label(charge)
                result["joint_scale"] = a.label(u)
                candidates.append((from_chain(2), result))
                continue
        candidates.append((segmented(d, fast, limited[f]), result))
    return min(candidates, key=lambda pair: a.unit.key(pair[0])) if candidates else None
