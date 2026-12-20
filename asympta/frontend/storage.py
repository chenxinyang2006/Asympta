"""Storage identity is separate from value conversion.

A direct object has one path for each field. The supported layout has no
bases, pointer traversal, dynamic dispatch or ambiguous reference targets.
"""

import re

from ..core.ir import SIZE, ite
from .clang import CALLS, WRAPPERS, member_call, strip

SEQUENCE = re.compile(
    r'^(?:const )?std::(?:(?:__1|__cxx11)::)?(vector|deque|basic_string|string|list|stack|queue)\b'
)
ASSIGN = {'=', '+=', '-=', '*=', '/=', '%=', '<<=', '>>=', '&=', '|=', '^='}


def type_of(node):
    return node.canonical or node.type


def is_integer_type(node) -> bool:
    t = type_of(node).replace('const ', '').rstrip('& ').strip()
    return t in {
        'int',
        'long',
        'long long',
        'unsigned int',
        'unsigned long',
        'unsigned long long',
        'short',
        'unsigned short',
        'size_t',
        'ptrdiff_t',
        'int64_t',
        'uint64_t',
        'int32_t',
        'uint32_t',
        'bool',
        'char',
    }


def sequence(node):
    return bool(SEQUENCE.match(type_of(node))) and not type_of(node).endswith('*')


def track(node):
    return is_integer_type(node) or sequence(node)


def record_of(program, node):
    name = type_of(node).removeprefix('const ').rstrip(' &').removeprefix('__asympta_source__::')
    record = program.records.get(name)
    if record and record.supported_default:
        return record


def location(node):
    """Stop precisely where the identity of the source object is lost."""
    while node and node.kind in WRAPPERS and len(node.kids) == 1:
        if (
            node.kind == 'MaterializeTemporaryExpr'
            or node.value_category == 'prvalue'
            or node.cast not in ('', 'NoOp')
        ):
            break
        node = node.kids[0]
    return node


class Store:
    def __init__(self, model, region, env, aliases, receiver=None):
        self.model, self.c, self.r = model, model.c, region
        self.env, self.aliases, self.receiver = env, aliases, receiver

    def ref(self, node):
        n = location(node)
        if not n:
            return None
        if n.kind == 'CXXThisExpr':
            return self.receiver
        if n.kind == 'DeclRefExpr':
            key = n.ref
        elif n.kind == 'MemberExpr' and n.kids:
            if n.ref in self.model.constants:
                return n.ref
            base = self.ref(n.kids[0])
            if not base:
                return None
            key = base + '.' + n.ref
        elif n.kind == 'BinaryOperator' and n.op == ',':
            return self.ref(n.kids[-1])
        else:
            return None
        return self.aliases.get(key, key)

    def cells(self, key):
        if not key:
            return set()
        prefix = key + '.'
        fields = {k for k in self.env if k.startswith(prefix)}
        fields.update(v for k, v in self.aliases.items() if k.startswith(prefix))
        return fields | {key}

    def set_value(self, key, value, act):
        if key in self.env and key != SIZE:
            self.env[key] = self.c.bind(ite(act, value, self.env[key]))

    def forget(self, keys, act, reason):
        for key in sorted(set(keys) & self.env.keys() - {SIZE}):
            self.set_value(key, self.opaque(reason), act)

    def exposed(self):
        may = self.model.escaped.copy()
        for key in self.model.addresses:
            may.update(self.cells(self.aliases.get(key, key)))
        return may

    def lvalues(self, arg):
        """Which objects can a store through arg touch, after evaluating arg?"""
        node = location(arg)
        if not node or node.kind == 'MaterializeTemporaryExpr':
            return set()
        if key := self.ref(node):
            return self.cells(key)
        if node.kind == 'ArraySubscriptExpr':
            return set()
        if (
            node.kind == 'CXXOperatorCallExpr'
            and strip(node.kids[0]).name == 'operator[]'
            and sequence(strip(node.kids[1]))
        ):
            return set()
        if node.kind in CALLS:
            targets = set()
            for a in node.kids[1:]:
                if a.value_category in ('lvalue', 'xvalue'):
                    targets.update(self.lvalues(a))
            if node.kind == 'CXXMemberCallExpr':
                _, obj = member_call(node)
                if obj:
                    targets.update(self.lvalues(obj))
            return targets
        if node.kind == 'ConditionalOperator':
            return self.lvalues(node.kids[1]) | self.lvalues(node.kids[2])
        if node.op in ASSIGN | {'++', '--'}:
            return self.lvalues(node.kids[0])
        return {self.ref(x) for x in node.walk() if x.kind == 'DeclRefExpr'}

    def external(self, args, act, reason):
        may = self.exposed()
        for a in args:
            if a.value_category in ('lvalue', 'xvalue') and not type_of(a).startswith('const '):
                may.update(self.lvalues(a))
        self.forget(may, act, reason)
        return self.opaque(reason)

    def unknown_effect(self, node, act, reason):
        may = self.exposed()
        for v in node.walk():
            if v.kind in ('DeclRefExpr', 'MemberExpr'):
                may.update(self.cells(self.ref(v)))
        self.forget(may, act, reason)
        return self.opaque(reason)

    def introduce(self, decl, value, key=None):
        key = key or decl.ref
        self.env[key] = self.c.bind(value)
        self.c.names[key] = decl.name or 'tmp'

    def bind_reference(self, key, init, source):
        """A reference to a prvalue owns its snapshot. An lvalue retains identity."""
        if not init or init.value_category not in ('lvalue', 'xvalue'):
            return False
        if location(init).kind == 'MaterializeTemporaryExpr':
            return False
        direct = source.ref(init)
        if direct and (direct in source.env or record_of(self.model.program, init)):
            self.aliases[key] = direct
        else:
            self.model.escaped.update(source.lvalues(init) & source.env.keys())
            self.r.losses.add('unresolved reference')
        return True
