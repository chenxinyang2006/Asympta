"""Decode Clang's JSON AST and enumerate sites in UTF-8 byte coordinates."""

from __future__ import annotations

import json
import re
import subprocess
from bisect import bisect_right
from dataclasses import dataclass

from ..core.ir import Site


class SourceError(ValueError):
    pass


@dataclass(eq=False, slots=True)
class Node:
    kind: str
    kids: tuple[Node, ...]
    op: str
    name: str
    ref: str
    value: str
    offset: int
    type: str
    postfix: bool
    has_else: bool
    storage: str = ''
    tls: str = ''
    cast: str = ''
    canonical: str = ''
    value_category: str = ''
    ctor_type: str = ''

    def walk(self):
        yield self
        for child in self.kids:
            if self.kind == 'LambdaExpr' and child.kind in ('CXXRecordDecl', 'CompoundStmt'):
                continue
            yield from child.walk()

    def split_if(self):
        end = len(self.kids) - (3 if self.has_else else 2)
        cond, yes = self.kids[end : end + 2]
        return self.kids[:end], cond, yes, self.kids[-1] if self.has_else else None


@dataclass(frozen=True, slots=True)
class Loop:
    init: Node | None
    test_decl: Node | None
    test: Node | None
    step: Node | None
    body: Node

    @classmethod
    def split(cls, node: Node) -> Loop:
        if node.kind == 'ForStmt':
            init, decl, test, step, body = node.kids
            return cls(
                init if init.kind else None,
                decl if decl.kind else None,
                test if test.kind else None,
                step if step.kind else None,
                body,
            )
        if node.kind == 'CXXForRangeStmt':
            _, sequence, _, _, test, step, _, body = node.kids
            return cls(sequence.kids[0].kids[-1], None, test, step, body)
        if node.kind == 'DoStmt':
            body, test = node.kids
            return cls(None, None, test, None, body)
        *prefix, test, body = node.kids
        return cls(None, prefix[0] if prefix else None, test, None, body)


def _node(obj) -> Node:
    ref = obj.get('referencedDecl', {})
    loc = obj.get('range', {}).get('begin', {})
    offset = loc.get('expansionLoc', loc).get('offset', -1)
    kids = obj.get('inner', [])
    filler = obj.get('array_filler')
    partial_init = (
        isinstance(filler, list)
        and bool(filler)
        and filler[0].get('kind') == 'ImplicitValueInitExpr'
    )
    if partial_init and not kids:
        kids = filler[1:]
    return Node(
        obj.get('kind', ''),
        tuple(_node(c) for c in kids),
        obj.get('opcode', ''),
        ref.get('name', obj.get('name', '')),
        obj.get('referencedMemberDecl') or ref.get('id', obj.get('id', '')),
        str(obj.get('value', '')),
        offset,
        obj.get('type', {}).get('qualType', ''),
        obj.get('isPostfix', False),
        obj.get('hasElse', False),
        obj.get('storageClass', ''),
        obj.get('tls', ''),
        obj.get('castKind', ''),
        obj.get('type', {}).get('desugaredQualType', ''),
        obj.get('valueCategory', ''),
        obj.get('ctorType', {}).get('qualType', ''),
    )


LOOPS = {'ForStmt', 'WhileStmt', 'DoStmt', 'CXXForRangeStmt'}
WRAPPERS = {
    'ImplicitCastExpr',
    'ParenExpr',
    'ConstantExpr',
    'ExprWithCleanups',
    'MaterializeTemporaryExpr',
    'CXXBindTemporaryExpr',
    'CXXStaticCastExpr',
    'CStyleCastExpr',
    'CXXFunctionalCastExpr',
    'FullExpr',
}
UNEVALUATED = {'UnaryExprOrTypeTraitExpr', 'CXXNoexceptExpr', 'TypeTraitExpr'}
CALLS = {'CallExpr', 'CXXMemberCallExpr', 'CXXOperatorCallExpr'}
CONSTRUCTIONS = {'CXXConstructExpr', 'CXXTemporaryObjectExpr'}
_FUNCTIONS = {'FunctionDecl', 'CXXMethodDecl', 'CXXConstructorDecl', 'CXXDestructorDecl'}


def strip(node: Node | None) -> Node | None:
    while node is not None and node.kind in WRAPPERS and len(node.kids) == 1:
        node = node.kids[0]
    return node


def member_call(node: Node | None) -> tuple[str, Node | None]:
    """If `node` is `obj.method(...)`, return `(method_name, obj)`."""
    n = strip(node)
    if n is None or n.kind != 'CXXMemberCallExpr' or not n.kids:
        return '', None
    fn = strip(n.kids[0])
    if fn and fn.kind == 'MemberExpr' and fn.kids:
        return fn.name, strip(fn.kids[0])
    return '', None


@dataclass(eq=False, slots=True)
class Function:
    name: str
    params: tuple[Node, ...]
    body: Node
    ref: str
    type: str = ''
    public: bool = True
    receiver: str = ''
    initializers: tuple[tuple[str, Node], ...] = ()

    def arguments(self, call: Node):
        if call.kind in CONSTRUCTIONS:
            return call.kids
        if call.kind == 'CXXOperatorCallExpr' and self.receiver:
            return call.kids[2:]
        return call.kids[1:]


@dataclass(frozen=True, slots=True)
class Record:
    fields: tuple[Node, ...]
    supported_default: bool


def initializers(func: Function):
    """Function initializers are visible to both call and site discovery."""
    for _, init in func.initializers:
        yield init
    for param in func.params:
        if param.kids:
            yield param.kids[-1]


def _expr_points(node: Node, top: bool):
    if node.kind in UNEVALUATED:
        return
    if node.kind == 'LambdaExpr':
        for child in node.kids:
            if child.kind not in ('CXXRecordDecl', 'CompoundStmt'):
                yield from _expr_points(child, False)
        return
    if node.kind in WRAPPERS:
        for child in node.kids:
            yield from _expr_points(child, top)
        return
    if node.kind in CALLS and not top:
        yield node, 'call'
    if node.kind == 'BinaryOperator' and node.op in ('&&', '||'):
        yield node.kids[1], 'logic_rhs'
    if node.kind == 'ConditionalOperator':
        yield node.kids[1], 'then_expr'
        yield node.kids[2], 'else_expr'
    for child in node.kids:
        yield from _expr_points(child, False)


def points(node: Node):
    """Enumerate all syntactic execution points in a statement subtree."""
    k = node.kind
    if k in ('CompoundStmt', 'AttributedStmt', 'LabelStmt'):
        for child in node.kids:
            yield from points(child)
    elif k == 'IfStmt':
        prefix, cond, yes, no = node.split_if()
        for child in prefix:
            yield from points(child)
        yield cond, 'if_cond'
        yield from _expr_points(cond, True)
        yield from points(yes)
        if no:
            yield from points(no)
    elif k in LOOPS:
        parts = Loop.split(node)
        init, cond, step, body = parts.init, parts.test, parts.step, parts.body
        if parts.test_decl:
            yield from points(parts.test_decl)
        for item, kind in ((init, 'loop_init'), (cond, 'loop_cond'), (step, 'loop_step')):
            if item:
                yield item, kind
                if k != 'CXXForRangeStmt' or item is init:
                    yield from _expr_points(item, True)
        if k == 'CXXForRangeStmt':
            yield node.kids[-2], 'decl'
        yield from points(body)
    elif k in ('CaseStmt', 'DefaultStmt'):
        yield from points(node.kids[-1])
    elif k in ('SwitchStmt', 'CXXTryStmt', 'CXXCatchStmt'):
        yield node, 'unsupported'
        for child in node.kids:
            if child.kind.endswith('Stmt'):
                yield from points(child)
    elif k and k != 'NullStmt':
        label = {
            'DeclStmt': 'decl',
            'ReturnStmt': 'return',
            'BreakStmt': 'break',
            'ContinueStmt': 'continue',
        }.get(k, 'stmt')
        yield node, label
        yield from _expr_points(node, True)


def _parse(data: bytes):
    flags = [
        'clang++',
        '-std=c++17',
        '-x',
        'c++',
        '-fsyntax-only',
        '-Wno-everything',
        '-fno-color-diagnostics',
        '-ferror-limit=2',
        '-Xclang',
        '-ast-dump=json',
    ]
    headers = list(re.finditer(rb'(?m)^[ \t]*#[ \t]*include[^\n]*\n', data))
    split = headers[-1].end() if headers else 0
    marker = b'namespace __asympta_source__ {\n' if split else b''
    if split:
        flags += ['-Xclang', '-ast-dump-filter=__asympta_source__']
        data = data[:split] + marker + data[split:] + b'\n}\n'
    proc = subprocess.run([*flags, '-'], input=data, capture_output=True, check=False)
    if proc.returncode:
        raise SourceError(proc.stderr.decode(errors='replace').strip()[:1800])
    try:
        root = json.loads(proc.stdout)
    except (ValueError, RecursionError) as e:
        raise SourceError('Could not decode Clang AST') from e
    return root.get('inner', []), len(marker)


def _declarations(items, prefix='', public=True):
    for item in items:
        k = item.get('kind')
        if item.get('isImplicit'):
            continue
        if k == 'FunctionTemplateDecl':
            definitions = [c for c in item.get('inner', ()) if c.get('kind') in _FUNCTIONS]
            concrete = [
                c
                for c in definitions
                if any(t.get('kind') == 'TemplateArgument' for t in c.get('inner', ()))
            ]
            yield from _declarations(concrete or definitions, prefix, public)
        elif k == 'ClassTemplateDecl':
            records = [
                c
                for c in item.get('inner', ())
                if c.get('kind') in ('CXXRecordDecl', 'ClassTemplateSpecializationDecl')
                and c.get('completeDefinition')
            ]
            concrete = [c for c in records if c['kind'] == 'ClassTemplateSpecializationDecl']
            yield from _declarations(concrete or records, prefix, public)
        elif k in ('NamespaceDecl', 'CXXRecordDecl', 'ClassTemplateSpecializationDecl'):
            if k != 'NamespaceDecl' and item.get('completeDefinition'):
                yield item, prefix, public
            name = item.get('name')
            child_prefix = prefix + (name + '::' if name else '')
            default = k == 'NamespaceDecl' or item.get('tagUsed') != 'class'
            yield from _declarations(item.get('inner', ()), child_prefix, default)
        elif k == 'AccessSpecDecl':
            public = item.get('access') == 'public'
        elif k == 'LinkageSpecDecl':
            yield from _declarations(item.get('inner', ()), prefix, public)
        else:
            yield item, prefix, public


def _closures(item):
    for child in item.get('inner', ()):
        if child.get('kind') == 'LambdaExpr':
            name = child.get('type', {}).get('qualType', '')
            for sub in child.get('inner', ()):
                if sub.get('kind') == 'CXXRecordDecl':
                    ops = [n for n in sub.get('inner', ()) if n.get('name') == 'operator()']
                    yield from _declarations(ops, name + '::')
                elif sub.get('kind') == 'CompoundStmt':
                    yield from _closures(sub)
        else:
            yield from _closures(child)


def _including_closures(elements):
    for item, prefix, public in _declarations(elements):
        yield item, prefix, public
        if item.get('kind') in _FUNCTIONS or item.get('kind') == 'VarDecl':
            yield from _closures(item)


class Program:
    def __init__(self, source: str):
        self.functions: dict[str, Function] = {}
        self.overloaded: set[str] = set()
        self.by_ref: dict[str, Function] = {}
        self.globals: list[Node] = []
        self.constructors: dict[tuple[str, str], Function] = {}
        self.records: dict[str, Record] = {}
        self.sites: dict[tuple[Node, str], Site] = {}

        data = source.encode('utf8')
        self.line_count = len(data.splitlines())
        self.starts = [0] + [m.end() for m in re.finditer(b'\n', data)]
        elements, shift = _parse(data)
        self.offset_shift = shift
        prior: dict[str, str] = {}

        def register(items):
            for expr, kind in items:
                offset = expr.offset - shift
                if 0 <= offset < len(data):
                    self.sites[expr, kind] = Site(*self.position(offset), kind)

        for item, prefix, public in _including_closures(elements):
            kind = item.get('kind')
            if kind in _FUNCTIONS and 'previousDecl' in item:
                prior[item['id']] = item['previousDecl']
            if kind in ('CXXRecordDecl', 'ClassTemplateSpecializationDecl'):
                children = item.get('inner', [])
                fields = tuple(_node(c) for c in children if c.get('kind') == 'FieldDecl')
                simple = (
                    item.get('tagUsed') in ('class', 'struct')
                    and not item.get('bases')
                    and not item.get('definitionData', {}).get('isPolymorphic')
                )
                self.records[prefix + item.get('name', '')] = Record(fields, simple)
            if kind == 'VarDecl':
                self.globals.append(_node(item))
            if kind not in _FUNCTIONS or not any(
                c.get('kind') == 'CompoundStmt' for c in item.get('inner', ())
            ):
                continue
            node = _node(item)
            func = Function(
                prefix + node.name,
                tuple(p for p in node.kids if p.kind == 'ParmVarDecl'),
                next(c for c in node.kids if c.kind == 'CompoundStmt'),
                node.ref,
                node.type,
                public,
                prefix.removesuffix('::')
                if node.kind in ('CXXMethodDecl', 'CXXConstructorDecl', 'CXXDestructorDecl')
                and node.storage != 'static'
                else '',
                tuple(
                    (child['anyInit']['id'], init.kids[-1])
                    for child, init in zip(item.get('inner', ()), node.kids)
                    if init.kind == 'CXXCtorInitializer' and init.kids and child.get('anyInit')
                ),
            )
            aliases = {p.ref: p for p in func.params if not p.canonical and p.type.endswith('&')}
            if aliases:
                for use in func.body.walk():
                    if use.kind == 'DeclRefExpr' and use.canonical and use.ref in aliases:
                        param = aliases.pop(use.ref)
                        param.canonical = use.canonical + (
                            ' &&' if param.type.endswith('&&') else ' &'
                        )
            if node.kind == 'CXXConstructorDecl':
                self.constructors[func.receiver, func.type] = func
            existing = self.functions.get(func.name)
            if not existing or (public and not existing.public):
                self.functions[func.name] = func
                self.overloaded.discard(func.name)
            elif public == existing.public:
                self.overloaded.add(func.name)
            decl = func.ref
            while decl:
                self.by_ref[decl] = func
                decl = prior.get(decl)
            register(points(func.body))
            for init in initializers(func):
                register(_expr_points(init, False))

        for record in self.records.values():
            for field in record.fields:
                for init in field.kids:
                    register(_expr_points(init, False))

    def position(self, offset: int) -> tuple[int, int]:
        """One-based line and byte column in the original source."""
        line = bisect_right(self.starts, offset)
        return line, offset - self.starts[line - 1] + 1

    def entry(self, entry: str, size: str) -> tuple[Function, int]:
        if entry in self.overloaded:
            raise SourceError(f'Ambiguous overloaded entry: {entry}')
        if entry not in self.functions:
            raise SourceError(f'Missing entry definition: {entry}')
        func = self.functions[entry]
        for idx, param in enumerate(func.params):
            if param.name == size:
                return func, idx
        raise SourceError(f'No size parameter named {size} in {entry}')

    def resolve(self, call: Node) -> Function | None:
        if call.kind in CONSTRUCTIONS:
            name = (call.canonical or call.type).removeprefix('__asympta_source__::')
            return self.constructors.get((name.split('<', 1)[0], call.ctor_type))
        fn = strip(call.kids[0]) if call.kids else None
        return self.by_ref.get(fn.ref) if fn else None
