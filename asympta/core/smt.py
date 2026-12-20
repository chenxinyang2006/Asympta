"""Region-local proof obligations, backed by the system libz3 SMT-LIB API."""

import ctypes as C
import re
import time
from collections import defaultdict
from contextlib import contextmanager
from functools import lru_cache


class Inconclusive(Exception):
    """No certificate can be issued for this solver call."""


@lru_cache(maxsize=1)
def _library():
    for name in ('libz3.so.4', 'libz3.so', 'libz3.dylib'):
        try:
            lib = C.CDLL(name)
        except OSError:
            continue
        p, s = C.c_void_p, C.c_char_p
        for key, result, args in [
            ('mk_config', p, []),
            ('del_config', None, [p]),
            ('mk_context', p, [p]),
            ('del_context', None, [p]),
            ('set_error_handler', None, [p, p]),
            ('get_error_code', C.c_uint, [p]),
            ('eval_smtlib2_string', s, [p, s]),
        ]:
            func = getattr(lib, 'Z3_' + key, None)
            if func is None:
                break
            func.restype, func.argtypes = result, args
        else:
            return lib


class RegionSolver:
    """Facts can only strengthen during one activation. Keep proofs, discard models."""

    def __init__(self, deadline, circuit, region):
        self.deadline = deadline
        self.circuit = circuit
        self.region = region
        self.proved = defaultdict(set)
        self.loaded = 0
        self.checks = 0

    def __enter__(self):
        self.lib = _library()
        if not self.lib or time.monotonic() >= self.deadline:
            raise Inconclusive('solver unavailable or out of time')
        config = self.lib.Z3_mk_config()
        self.ctx = self.lib.Z3_mk_context(config)
        self.lib.Z3_del_config(config)
        self.lib.Z3_set_error_handler(self.ctx, None)
        try:
            self.send("(set-option :timeout 3000)")
            self.sync()
            facts = list(self.region.step_facts())
            if facts:
                self.send(f"(assert {conjunction(*facts)})")
            return self
        except Exception:
            self.lib.Z3_del_context(self.ctx)
            raise

    def __exit__(self, *exc):
        self.lib.Z3_del_context(self.ctx)

    def send(self, code):
        if time.monotonic() >= self.deadline:
            raise Inconclusive('verification budget exhausted')
        data = self.lib.Z3_eval_smtlib2_string(self.ctx, code.encode('ascii'))
        if self.lib.Z3_get_error_code(self.ctx) or data is None or b'(error' in data:
            raise Inconclusive('solver rejected a query')
        return data.decode('ascii').strip()

    def sync(self):
        """A child activation may have appended symbols since our last check."""
        lines = self.circuit.smt
        if self.loaded < len(lines):
            self.send("\n".join(lines[self.loaded :]))
            self.loaded = len(lines)

    @contextmanager
    def query(self, definitions, assertion):
        """Keep temporary names and counterexample constraints local to one check."""
        self.checks += 1
        answer = self.send('\n'.join(['(push)', *definitions, assertion, '(check-sat)']))
        try:
            yield answer
        finally:
            self.send('(pop)')

    def refuted(self, assumptions, claims):
        """Return indices falsified by one model. Only UNSAT discharges all."""
        known = self.proved[tuple(assumptions)]
        pending = [i for i, x in enumerate(claims) if x not in known]
        if not pending:
            return []
        ids = [f'b{i}' for i in range(len(pending))]
        defs = [f'(define-fun {b} () Bool {claims[i]})' for b, i in zip(ids, pending)]
        cond = ' '.join(assumptions)
        check = f"(assert (and true {cond} (not (and {' '.join(ids)}))))"
        with self.query(defs, check) as answer:
            if answer == 'unsat':
                known.update(claims)
                return []
            if answer == 'sat':
                model = self.send(f"(get-value ({' '.join(ids)}))")
                bad = [pending[int(k)] for k in re.findall(r'\(b(\d+)\s+false\)', model)]
                if bad:
                    return bad
            raise Inconclusive('no definite induction result')


def keep(solver, assumptions, candidates):
    """Discharge many universal implications together by pruning countermodels."""
    items = list(candidates.items())
    while items:
        invalid = set(solver.refuted(assumptions, [e for _, e in items]))
        if not invalid:
            break
        items = [item for i, item in enumerate(items) if i not in invalid]
    return dict(items)


def disproved(solver, context):
    return not solver.refuted(context, ["false"])


def conjunction(*terms):
    return "(and true " + " ".join(terms) + ")"


def inductive(z, context, start, current, successors):
    """Houdini iteration over one initial state and any number of guarded successors.

    Keys are the same candidate evaluated in different states. Delete a candidate
    only on a countermodel. Every retained fact is proved for all transitions.
    """
    candidates = keep(z, context, start)
    while candidates:
        hypotheses = (*context, *(current[k] for k in candidates))
        if len(successors) == 1:
            guard, post = successors[0]
            proved = keep(z, (*hypotheses, guard), {k: post[k] for k in candidates})
        else:
            proved = keep(
                z,
                hypotheses,
                {
                    k: conjunction(*(f"(=> {guard} {post[k]})" for guard, post in successors))
                    for k in candidates
                },
            )
        if len(proved) == len(candidates):
            break
        candidates = proved
    return {k: current[k] for k in candidates}
