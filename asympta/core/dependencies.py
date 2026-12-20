"""Control dependencies across activation boundaries and origin diagnostics."""

from collections import defaultdict

from .ir import SIZE


def control_symbols(model):
    """Collect a conservative search slice. Omitting a fact only loses precision."""
    c = model.c
    roots = []
    definitions = {}
    for r in [model.root, *model.regions]:
        roots.extend(r.controls())
        roots.extend(e.enabled for e in r.events)
        for k in r.pre:
            if k != SIZE:
                definitions[r.pre[k]] = [
                    r.initial[k],
                    r.post.get(k, r.pre[k]),
                    *(edge.args[k] for edge in r.edges),
                ]
        for k in r.outputs:
            definitions[r.outputs[k]] = [r.pre[k]]
        if r.exit_value and r.return_expr:
            definitions[r.exit_value] = [r.return_expr, r.guard, r.return_guard]
        if r.exit_return:
            definitions[r.exit_return] = [r.return_guard]
        for k, value in r.failed.items():
            if k in r.outputs:
                definitions[r.outputs[k]].append(value)
        if r.return_expr and r.call_result:
            definitions[r.call_result] = [r.return_expr]
            for edge in r.edges:
                definitions[edge.result] = [r.return_expr]
    c.links = definitions
    c.control = c.dependencies_of(roots)
    c.origins = {r.pre[k]: r.initial[k] for r in model.regions for k in r.pre if k != SIZE}
    return c.control


def sources(model):
    """Possible opaque inputs to a site's control slice, not a failure diagnosis."""
    result = defaultdict(set)
    if not model.sources:
        return result

    def visit(r, outer):
        controls = outer | model.c.dependencies_of(r.controls())
        for ev in r.events:
            refs = controls | model.c.dependencies_of([ev.enabled])
            result[ev.site].update(model.sources[v] for v in refs if v in model.sources)
        for child in r.children:
            visit(child, controls)

    visit(model.root, set())
    return result
