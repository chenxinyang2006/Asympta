"""Turn each loop into a relation. Uninterpreted data and unknown effects are distinct."""

from __future__ import annotations

from collections import Counter

from ..core.ir import (
    FALSE,
    SIZE,
    TRUE,
    Circuit,
    Event,
    Region,
    both,
    either,
    ite,
    neg,
    number,
)
from .arithmetic import binary, resolve_constants, truth
from .calls import call, fields, invoke
from .clang import (
    CALLS,
    CONSTRUCTIONS,
    LOOPS,
    UNEVALUATED,
    WRAPPERS,
    Loop,
    Program,
    initializers,
    strip,
)
from .storage import ASSIGN, Store, record_of, sequence, track, type_of

CONTROL = {'ReturnStmt', 'BreakStmt', 'ContinueStmt'}


class Model:
    def __init__(self, program: Program, entry, size):
        self.program = program
        self.c = Circuit()
        self.root = Region('entry')
        self.unsupported = {}
        self.escaped = set()
        self.addresses = set()
        self.rec_headers = set()
        self.stack = []
        self.invocations = 0
        self.regions = []
        self.recurs = {}
        self.sites = program.sites
        self.constants = {}
        self.sources = {}
        for site, count in Counter(self.sites.values()).items():
            if count > 1:
                self.unsupported[site] = "overlapping source locations"
        f, index = program.entry(entry, size)
        # Inline acyclic paths between recursive headers. A return to the same
        # header becomes one edge, even when it went through another function.
        visited = set()
        active = set()

        def visit(func):
            if func in active:
                self.rec_headers.add(func)
            elif func not in visited:
                active.add(func)
                visited.add(func)
                roots = [func.body, *initializers(func)]
                for x in (n for root in roots for n in root.walk()):
                    if x.kind in CALLS | CONSTRUCTIONS:
                        sub = program.resolve(x)
                        if sub:
                            visit(sub)
                    if x.kind == 'UnaryOperator' and x.op == '&':
                        self.addresses.update(q.ref for q in x.walk() if q.kind == 'DeclRefExpr')
                active.remove(func)

        visit(f)
        args = ['n' if j == index else self.c.fresh() for j in range(len(f.params))]
        env = {SIZE: 'n'}
        flow = Flow(self, self.root, env, {})
        pure = WRAPPERS | {
            'IntegerLiteral',
            'CXXBoolLiteralExpr',
            'UnaryOperator',
            'BinaryOperator',
        }
        for decl in program.globals:
            if (
                type_of(decl).startswith('const ')
                and track(decl)
                and decl.kids
                and all(n.kind in pure for n in decl.kids[-1].walk())
            ):
                value = flow.expr(decl.kids[-1], TRUE)
                if self.c.integer(value) is not None:
                    self.constants[decl.ref] = value
        invoke(flow, f, args, (), TRUE)
        resolve_constants(self)

    def unknown_sites(self, node, reason, seen=None):
        """A missing invocation cannot be silently dropped from a shared site's total."""
        if seen is None:
            seen = set()
        nodes = set(node.walk())
        for (n, _), site in self.sites.items():
            if n in nodes:
                self.unsupported[site] = reason
        for x in nodes:
            if x.kind in CALLS | CONSTRUCTIONS:
                f = self.program.resolve(x)
                if f and f not in seen:
                    seen.add(f)
                    self.unknown_sites(f.body, reason, seen)


class Flow(Store):
    def __init__(self, model, region, env, aliases, receiver=None):
        super().__init__(model, region, env, aliases, receiver)
        self.broken = FALSE
        self.returned = FALSE
        self.result = None
        self.in_test = False
        self.frame = None
        self.current = None

    def fork(self, region, values, receiver):
        return Flow(self.model, region, values, self.aliases.copy(), receiver)

    def opaque(self, reason):
        self.r.losses.add(reason)
        v = self.c.fresh()
        if self.current:
            self.model.sources[v] = (reason, self.current.offset - self.model.program.offset_shift)
        return v

    def record(self, node, kind, act):
        site = self.model.sites.get((node, kind))
        if site:
            scope = self.frame if kind == 'return' else None
            self.r.events.append(Event(site, act, self.in_test, scope))

    def declare(self, node, act):
        for d in node.kids:
            if d.kind != 'VarDecl':
                self.unknown_effect(d, act, 'unmodeled declaration')
                self.model.unknown_sites(d, 'unmodeled declaration')
                continue
            init = d.kids[-1] if d.kids else None
            record = record_of(self.model.program, d)
            value = self.expr(init, act, d.ref if record else None) if init else self.c.fresh()
            if d.storage or d.tls:
                self.r.losses.add('nonautomatic storage')
                continue
            if '&' in type_of(d) and self.bind_reference(d.ref, init, self):
                continue
            if track(d) or (init and sequence(init)):
                self.introduce(d, value)

    def update(self, e, act):
        lhs = e.kids[0]
        b = self.expr(e.kids[1], act) if len(e.kids) == 2 else '1'
        # Evaluate the location once, even when its rightmost operand has a
        # known identity (a comma expression may also write another variable).
        if lhs.kind != 'DeclRefExpr':
            self.expr(lhs, act)
        key = self.ref(lhs)
        if key not in self.env:
            self.forget(self.exposed() | self.lvalues(lhs), act, 'indirect store')
            return b if e.op == '=' else self.opaque('indirect update')
        a = self.env[key]
        op = e.op
        if op == '=':
            v = b
        else:
            v = binary(self, op[:-1], a, b)
            if type_of(lhs) == 'bool':
                v = ite(truth(v), '1', '0')
        self.set_value(key, v, act)
        return a if e.postfix else self.c.bind(v)

    def expr(self, e, act, dest=None):
        old, self.current = self.current, e
        try:
            return self.evaluate(e, act, dest)
        finally:
            self.current = old

    def evaluate(self, e, act, dest):
        if not e or not e.kind:
            return self.c.fresh()
        k = e.kind
        if k in UNEVALUATED:
            return self.opaque('unevaluated expression')
        if k in WRAPPERS and len(e.kids) == 1:
            v = self.expr(e.kids[0], act, dest)
            if e.cast == 'IntegralToBoolean':
                return ite(truth(v), '1', '0')
            if e.cast in (
                'FloatingToIntegral',
                'FloatingToBoolean',
                'PointerToIntegral',
                'PointerToBoolean',
            ):
                return self.opaque('conversion')
            return v
        if k in ('IntegerLiteral', 'CharacterLiteral'):
            v = int(e.value)
            self.c.coefficient = max(self.c.coefficient, abs(v))
            if 1 < abs(v) <= 1024:
                self.r.literals.add(abs(v))
            return number(v)
        if k == 'CXXBoolLiteralExpr':
            return '1' if e.value.lower() == 'true' else '0'
        if k in ('DeclRefExpr', 'MemberExpr'):
            if k == 'MemberExpr' and e.kids:
                self.expr(e.kids[0], act)
            key = self.ref(e)
            if key in self.env:
                return self.env[key]
            if key in self.model.constants:
                return self.model.constants[key]
            if track(e):
                return self.opaque('untracked storage')
            return self.c.fresh()
        if k == 'ImplicitValueInitExpr' and track(e):
            return '0'
        if k in CALLS | CONSTRUCTIONS:
            return self.c.bind(call(self, e, act, dest))
        if k == 'InitListExpr' and (record := record_of(self.model.program, e)):
            fields(self, dest or e.ref, record, act, aggregate=e.kids)
            return self.c.fresh()
        if (k in ('BinaryOperator', 'CompoundAssignOperator') and e.op in ASSIGN) or (
            k == 'UnaryOperator' and e.op in ('++', '--')
        ):
            return self.update(e, act)
        if k == 'ArraySubscriptExpr':
            for x in e.kids:
                self.expr(x, act)
            return self.opaque('element')
        if k == 'UnaryOperator':
            a = self.expr(e.kids[0], act)
            if e.op == '+':
                return a
            if e.op == '-':
                return self.c.bind(f"(- {a})")
            if e.op == '!':
                return ite(truth(a), '0', '1')
            return self.opaque('unary operator')
        if k == 'BinaryOperator':
            l, h = e.kids
            a = self.expr(l, act)
            if e.op in ('&&', '||'):
                test = self.c.flag(truth(a))
                rhs = self.c.flag(both(act, test if e.op == '&&' else neg(test)))
                self.record(h, 'logic_rhs', rhs)
                b = self.expr(h, rhs)
                return self.c.bind(
                    ite((both if e.op == '&&' else either)(test, truth(b)), '1', '0')
                )
            b = self.expr(h, act)
            if e.op == ',':
                return b
            return self.c.bind(binary(self, e.op, a, b))
        if k == 'ConditionalOperator':
            cond, y, z = e.kids
            take = self.c.flag(truth(self.expr(cond, act)))
            yes, no = self.c.flag(both(act, take)), self.c.flag(both(act, neg(take)))
            self.record(y, 'then_expr', yes)
            self.record(z, 'else_expr', no)
            return self.c.bind(ite(take, self.expr(y, yes), self.expr(z, no)))
        if k == 'DeclStmt':
            self.declare(e, act)
            return self.c.fresh()
        if k in ('CXXNewExpr', 'CXXDeleteExpr', 'InitListExpr', 'CXXStdInitializerListExpr'):
            for child in e.kids:
                self.expr(child, act)
            return self.opaque('untracked storage')
        if k in (
            'CXXThisExpr',
            'StringLiteral',
            'FloatingLiteral',
            'CXXDefaultArgExpr',
            'GNUNullExpr',
            'CXXNullPtrLiteralExpr',
        ):
            return self.c.fresh()
        self.model.unknown_sites(e, 'unmodeled expression')
        return self.unknown_effect(e, act, 'unmodeled expression')

    def execute(self, node, act):
        if not node:
            return act
        k = node.kind
        if k == 'NullStmt':
            return act
        if k in ('CompoundStmt', 'AttributedStmt', 'LabelStmt'):
            locals_before = set(self.env)
            for child in node.kids:
                act = self.execute(child, act)
            for key in self.env.keys() - locals_before:
                del self.env[key]
            return act
        if k == 'IfStmt':
            prefix, cond, yes, no = node.split_if()
            for x in prefix:
                act = self.execute(x, act)
            self.record(cond, 'if_cond', act)
            take = self.c.flag(truth(self.expr(cond, act)))
            a = self.c.flag(both(act, take))
            b = self.c.flag(both(act, neg(take)))
            y = self.execute(yes, a)
            z = self.execute(no, b) if no else b
            return act if (y, z) == (a, b) else self.c.flag(either(y, z))
        if k in CONTROL:
            self.record(
                node,
                {'BreakStmt': 'break', 'ContinueStmt': 'continue', 'ReturnStmt': 'return'}[k],
                act,
            )
            if k == 'ReturnStmt':
                if node.kids:
                    v = self.expr(node.kids[0], act)
                    self.result = self.c.bind(ite(act, v, self.result or self.c.fresh()))
                self.returned = self.c.flag(either(self.returned, act))
            elif k == 'BreakStmt':
                self.broken = self.c.flag(either(self.broken, act))
            return FALSE
        if k in LOOPS:
            return self.loop(node, act)
        if k.endswith('Stmt') and k != 'DeclStmt':
            self.model.unknown_sites(node, 'unsupported control region')
            self.unknown_effect(node, act, 'unsupported control region')
            # Include the path skipping the suffix, even if a continue was hidden.
            if any(s.kind == 'ReturnStmt' for s in node.walk()):
                self.returned = self.c.flag(either(self.returned, both(act, self.c.flag())))
            return self.c.flag(both(act, self.c.flag()))
        self.record(node, 'decl' if k == 'DeclStmt' else 'stmt', act)
        self.expr(node, act)
        return act

    def loop(self, node, act):
        parts = Loop.split(node)
        init, cond, step, body = parts.init, parts.test, parts.step, parts.body
        before = set(self.env)
        is_range = node.kind == 'CXXForRangeStmt'
        posttest = node.kind == 'DoStmt'
        if init:
            self.record(init, 'loop_init', act)
        length = None
        if is_range:
            value = self.expr(init, act)
            if sequence(strip(init)):
                length = value
        elif init:
            self.expr(init, act)
        r = Region(
            'loop', act, is_range=is_range, range_length=length, parent=self.r, at_test=self.in_test
        )
        self.r.children.append(r)
        self.model.regions.append(r)
        r.initial = self.env.copy()
        r.pre = {k: 'n' if k == SIZE else self.c.fresh() for k in self.env}
        f = self.fork(r, r.pre.copy(), self.receiver)
        f.frame = self.frame
        if is_range:
            r.guard = self.c.flag()
            f.in_test = True
            f.record(cond, 'loop_cond', TRUE)
            f.in_test = False
            f.record(node.kids[-2], 'decl', TRUE)
        elif cond and not posttest:
            f.in_test = True
            if parts.test_decl:
                f.execute(parts.test_decl, TRUE)
            f.record(cond, 'loop_cond', TRUE)
            r.guard = self.c.flag(truth(f.expr(cond, TRUE)))
            f.in_test = False
            r.failed = {k: f.env[k] for k in r.pre if f.env[k] != r.pre[k]}
        f.execute(body, TRUE)
        back = self.c.flag(neg(either(f.broken, f.returned)))
        if step:
            f.record(step, 'loop_step', back)
            if not is_range:
                f.expr(step, back)
        if posttest:
            f.record(cond, 'loop_cond', back)
            back = self.c.flag(both(back, truth(f.expr(cond, back))))
        r.back = back
        r.post = {k: f.env[k] for k in r.pre}
        r.return_guard = f.returned
        r.return_expr = f.result
        if is_range and self.ref(init) in r.pre and r.pre[self.ref(init)] != r.post[self.ref(init)]:
            r.range_length = None
            r.losses.add('range may change length')
        for key in r.pre:
            if r.pre[key] == r.post[key] and r.pre[key] != r.initial[key]:
                r.facts.append(f"(= {r.pre[key]} {r.initial[key]})")
            if key in before and (key in r.failed or r.pre[key] != r.post[key]):
                r.outputs[key] = self.c.fresh()
                self.set_value(key, r.outputs[key], act)
        r.next_body = r.back
        if cond and not is_range and not posttest:
            # A last, possibly truncated step need not meet the progress
            # requirement for iterations followed by another body execution.
            nxt = self.c.replay(r.guard, {r.pre[k]: r.post[k] for k in r.pre})
            r.next_body = self.c.flag(both(back, nxt))
            if (
                back == TRUE
                and not r.test_writes
                and not any(
                    x.kind in ('BreakStmt', 'ReturnStmt', 'CXXTryStmt') for x in body.walk()
                )
            ):
                exit_state = {}
                for k, p in r.pre.items():
                    if p == r.post[k]:
                        exit_state[p] = r.initial[k]
                    elif k in r.outputs:
                        exit_state[p] = r.outputs[k]
                    else:
                        exit_state[p] = self.c.fresh()
                r.final_fact = neg(self.c.replay(r.guard, exit_state))
        for key in self.env.keys() - before:
            del self.env[key]
        if r.return_guard != FALSE:
            r.exit_return = self.c.flag()
            r.exit_value = self.c.fresh()
            leaves = self.c.flag(both(act, r.exit_return))
            self.returned = self.c.flag(either(self.returned, leaves))
            self.result = self.c.bind(ite(leaves, r.exit_value, self.result or self.c.fresh()))
            return self.c.flag(both(act, neg(leaves)))
        return act
