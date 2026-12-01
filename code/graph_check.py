"""Independent DAG expansion and lowest-stable-ancestor restriction for finite checks."""
from functools import cache


def graph(term):
    arcs, leaf = {}, {}
    def node(*children):
        i = len(arcs)
        arcs[i] = set(children)
        return i
    def expand(t):
        if t[0] == 0:
            v = node(); leaf[v] = t[1]
            return v
        if t[0] == 1:
            return node(expand(t[1]), expand(t[2]))
        bottom = node(expand(t[1]))
        def side(xs):
            v = bottom
            for x in reversed(xs):
                v = node(expand(x), v)
            return v
        return node(side(t[2]), side(t[3]))
    root = expand(term)
    return root, arcs, leaf


def restricted_graph(term, keep):
    root, arcs, leaf = graph(term)
    paths = []
    def visit(v, trail):
        if leaf.get(v) in keep:
            paths.append(trail + (v,))
        for w in arcs[v]:
            visit(w, trail+(v,))
    visit(root, ())
    common = set.intersection(*(set(path) for path in paths))
    lsa = next(v for v in reversed(paths[0]) if v in common)
    sub = {}
    for path in paths:
        suffix = path[path.index(lsa):]
        for v in suffix:
            sub.setdefault(v, set())
        for v, w in zip(suffix, suffix[1:]):
            sub[v].add(w)
    while True:
        parents = {v:set() for v in sub}
        for v, ws in sub.items():
            for w in ws:
                parents[w].add(v)
        v = next((v for v in sub if len(parents[v]) == len(sub[v]) == 1), None)
        if v is None:
            break
        p, = parents[v]; w, = sub[v]
        sub[p].remove(v); sub[p].add(w); del sub[v]
    return lsa, sub, leaf


def canonical(raw):
    root, arcs, leaf = raw
    @cache
    def descendants(v):
        return (leaf[v],) if not arcs[v] else tuple(sorted(set().union(*(descendants(c) for c in arcs[v]))))
    order, records = {}, []
    def walk(v):
        if v not in order:
            order[v] = len(records); records.append(None)
            outgoing = sorted(arcs[v], key=descendants)
            assert len({descendants(c) for c in outgoing}) == len(outgoing)
            records[order[v]] = (leaf.get(v), tuple(walk(c) for c in outgoing))
        return order[v]
    walk(root)
    return tuple(records)
