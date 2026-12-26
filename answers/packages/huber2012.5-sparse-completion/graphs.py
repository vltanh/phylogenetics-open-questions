"""Graph restriction check using arc deletion, suppression and explicit vertex keys."""
from functools import cache
from itertools import count


def graph(tree):
    edges, leaves, ids = set(), {}, count()

    def vertex(t):
        v = next(ids)
        if t[0] == "t":
            leaves[t[1]] = v
        else:
            attach(t[1], v)
        return v

    def attach(f, v):
        for u in f:
            if u[0] == "b":
                edges.add((v, vertex(u[1])))
            else:
                bottom = next(ids)
                attach(u[1], bottom)
                for seq in list(u[2]) + [()] * (2 - len(u[2])):
                    a = v
                    for side in seq:
                        b = next(ids)
                        edges.add((a, b))
                        attach(side, b)
                        a = b
                    edges.add((a, bottom))

    return vertex(tree), edges, leaves


def key(tree, xs):
    source, arcs, leaves = graph(tree)
    target = {leaves[x]: x for x in xs}
    keep = set(target)
    while True:
        bigger = keep | {a for a, b in arcs if b in keep}
        if bigger == keep:
            break
        keep = bigger
    arcs = {(a, b) for a, b in arcs if b in keep}
    while True:
        while len(out := [b for a, b in arcs if a == source]) == 1:
            arcs.remove((source, out[0]))
            keep.remove(source)
            source = out[0]
        for x in keep:
            inc = [a for a, b in arcs if b == x]
            out = [b for a, b in arcs if a == x]
            if len(inc) == len(out) == 1:
                arcs.remove((inc[0], x))
                arcs.remove((x, out[0]))
                arcs.add((inc[0], out[0]))
                keep.remove(x)
                break
        else:
            break

    @cache
    def code(x):
        if x in target:
            return ("t", target[x])
        return ("n", tuple(sorted(code(b) for a, b in arcs if a == x)))

    assert len(set(map(code, keep))) == len(keep)
    return code(source), frozenset((code(a), code(b)) for a, b in arcs)
