"""Bind an activation, including the receiver and initialization before its body."""

from ..core.ir import TRUE, Edge, Region, ite
from .clang import CONSTRUCTIONS, member_call, strip
from .storage import is_integer_type, record_of, sequence, track, type_of


def fields(flow, dest, record, act, *, aggregate=None, explicit=()):
    """Clang lists fields and semantic aggregate elements in declaration order."""
    overrides = dict(explicit)
    for i, field in enumerate(record.fields):
        key = dest + '.' + field.ref
        init = overrides.get(field.ref)
        if aggregate is not None and i < len(aggregate):
            init = aggregate[i]
        implicit = not init or init.kind == 'CXXDefaultInitExpr'
        if implicit:
            init = field.kids[-1] if field.kids else None
        receiver = flow.receiver
        if implicit:
            flow.receiver = dest
        value = flow.expr(init, act, key) if init else flow.c.fresh()
        if '&' in type_of(field) and flow.bind_reference(key, init, flow):
            flow.receiver = receiver
            continue
        flow.receiver = receiver
        if track(field) or (init and sequence(init)):
            flow.introduce(field, value, key)


def recursive_writes(flow, f, args, receiver, act):
    for p, arg in zip(f.params, args):
        if '&' in type_of(p) and not type_of(p).startswith('const '):
            flow.forget(flow.lvalues(arg), act, 'recursive write')
    flow.forget(flow.exposed() | flow.cells(receiver), act, 'recursive escape')


def edge(flow, f, values, actuals, receiver, act):
    m = flow.model
    root = m.recurs.get(f)
    parent = flow.r
    loops = []
    while parent.kind == 'loop':
        loops.append(parent)
        parent = parent.parent
    result = flow.opaque('recursive result')
    if (
        root
        and root is parent
        and len(values) == len(f.params)
        and not flow.in_test
        and not any(r.at_test for r in loops)
    ):
        args = {p.ref: v for p, v in zip(f.params, values) if p.ref in root.pre}
        root.edges.append(Edge(act, args, result, tuple(reversed(loops))))
        if len(loops) == 1:
            loops[0].requested_counts.add(act)
    else:
        if root:
            root.invalid = 'interleaved recursive cycles or test'
        m.unknown_sites(f.body, 'recursive composition unresolved')
    recursive_writes(flow, f, actuals, receiver, act)
    return result


def invoke(flow, f, values, actuals, act, receiver=None, *, constructing=False):
    m, c = flow.model, flow.c
    if f in m.stack:
        return edge(flow, f, values, actuals, receiver, act)
    reason = None
    if len(m.stack) >= 24 or m.invocations >= 128 or len(values) != len(f.params):
        reason = 'callee expansion limit or unresolved binding'
    elif any(x.kind in ('GotoStmt', 'IndirectGotoStmt', 'AddrLabelExpr') for x in f.body.walk()):
        reason = 'unstructured jump'
    if reason:
        m.unknown_sites(f.body, reason)
        flow.forget(flow.env, act, reason)
        return flow.opaque(reason)
    m.invocations += 1
    region = flow.r
    recursive = f in m.rec_headers
    if recursive:
        region = Region('rec', act, parent=flow.r, at_test=flow.in_test)
        flow.r.children.append(region)
        m.regions.append(region)
        m.recurs[f] = region
    child = flow.fork(region, flow.env.copy(), receiver)
    child.in_test = flow.in_test and not recursive
    child.frame = (region, TRUE if recursive else act, child.in_test)
    if recursive:
        # A method can see a different receiver state at each recursive depth.
        child.forget(child.cells(receiver), TRUE, 'recursive receiver')
    for j, (p, v) in enumerate(zip(f.params, values)):
        if recursive and track(p):
            region.initial[p.ref] = v
            region.pre[p.ref] = c.fresh()
            child.introduce(p, region.pre[p.ref])
        elif (
            not recursive
            and actuals
            and '&' in type_of(p)
            and child.bind_reference(p.ref, actuals[j], flow)
        ):
            continue
        elif track(p):
            child.introduce(p, v)
    m.stack.append(f)
    if constructing:
        record = m.program.records.get(f.receiver)
        if record and record.supported_default:
            fields(child, receiver, record, act, explicit=f.initializers)
        else:
            child.forget(child.env, act, 'unresolved constructor layout')
    child.execute(f.body, TRUE if recursive else act)
    m.stack.pop()
    if recursive:
        del m.recurs[f]
        recursive_writes(flow, f, actuals, receiver, act)
        region.return_expr = child.result
        region.call_result = flow.opaque('recursive result')
        return region.call_result
    for key in flow.env:
        if key in child.env and child.env[key] != flow.env[key]:
            flow.set_value(key, child.env[key], act)
    if constructing:
        prefix = receiver + '.'
        flow.env.update((k, v) for k, v in child.env.items() if k.startswith(prefix))
        flow.aliases.update((k, v) for k, v in child.aliases.items() if k.startswith(prefix))
    return child.result if child.result is not None else c.fresh()


def member(flow, e, act):
    name, obj = member_call(e)
    if not obj or not sequence(obj) or flow.ref(obj) not in flow.env:
        return None
    key = flow.ref(obj)
    args = e.kids[1:]
    values = [flow.expr(q, act) for q in args]
    old = flow.env[key]
    if name in ('size', 'length'):
        return old
    if name == 'empty':
        return ite(f"(= {old} 0)", '1', '0')
    if name in ('push_back', 'emplace_back', 'push_front', 'emplace_front', 'push'):
        flow.set_value(key, f"(+ {old} 1)", act)
    elif name in ('pop_back', 'pop_front', 'pop'):
        flow.set_value(key, f"(- {old} 1)", act)
    elif name == 'clear':
        flow.set_value(key, '0', act)
    elif (name == 'resize' and values) or (
        name == 'assign' and len(args) == 2 and is_integer_type(args[0])
    ):
        flow.set_value(key, values[0], act)
    elif name == 'swap' and args and flow.ref(args[0]) in flow.env:
        flow.set_value(key, values[0], act)
        flow.set_value(flow.ref(args[0]), old, act)
    elif name not in (
        'reserve',
        'begin',
        'end',
        'cbegin',
        'cend',
        'rbegin',
        'rend',
        'back',
        'front',
        'top',
        'at',
        'data',
        'capacity',
        'shrink_to_fit',
    ):
        flow.forget({key}, act, 'unmodeled container method')
        return flow.external(args, act, 'unmodeled container method')
    return flow.c.fresh()


def call(flow, e, act, dest):
    flow.record(e, 'call', act)
    program = flow.model.program
    f = program.resolve(e)
    if f:
        args = list(f.arguments(e))
        for i, (a, p) in enumerate(zip(args, f.params)):
            if a.kind == 'CXXDefaultArgExpr' and p.kids:
                args[i] = p.kids[-1]
        constructing = e.kind in CONSTRUCTIONS
        receiver = None
        if constructing:
            receiver = dest or e.ref
        elif f.receiver:
            obj = e.kids[1] if e.kind == 'CXXOperatorCallExpr' else member_call(e)[1]
            if obj:
                flow.expr(obj, act)
                receiver = flow.ref(obj)
                if not receiver:
                    flow.forget(flow.lvalues(obj), act, 'unresolved receiver')
        values = [flow.expr(a, act) for a in args]
        return invoke(flow, f, values, args, act, receiver, constructing=constructing)
    if e.kind == 'CXXMemberCallExpr':
        v = member(flow, e, act)
        if v is not None:
            return v
    if e.kind in CONSTRUCTIONS:
        real = [a for a in e.kids if a.kind != 'CXXDefaultArgExpr']
        args = [flow.expr(a, act) for a in real]
        if sequence(e):
            if not real:
                return '0'
            if len(real) == 1 and sequence(real[0]):
                return args[0]
            if 'size_type' in e.ctor_type and is_integer_type(real[0]):
                return args[0]
            return flow.opaque('container initializer')
        if not real and (record := record_of(program, e)):
            fields(flow, dest or e.ref, record, act)
            return flow.c.fresh()
        return flow.external(real, act, 'construction')
    if e.kind == 'CXXOperatorCallExpr' and len(e.kids) == 3:
        op = strip(e.kids[0]).name
        target, source = e.kids[1:]
        if sequence(target):
            if op == 'operator[]':
                flow.expr(target, act)
                flow.expr(source, act)
                return flow.opaque('element')
            if op == 'operator=' and sequence(source) and flow.ref(target) in flow.env:
                v = flow.expr(source, act)
                flow.set_value(flow.ref(target), v, act)
                if source.value_category == 'xvalue':
                    flow.forget(flow.lvalues(source), act, 'moved container')
                return v
    for arg in e.kids:
        flow.expr(arg, act)
    if e.kind == 'CXXMemberCallExpr':
        _, obj = member_call(e)
        if obj:
            flow.forget(flow.lvalues(obj), act, 'unknown receiver')
    return flow.external(e.kids[1:], act, 'external call')
