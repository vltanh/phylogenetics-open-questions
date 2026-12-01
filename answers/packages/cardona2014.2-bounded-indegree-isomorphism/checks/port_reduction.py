#!/usr/bin/env python3
"""Exact reference semantics for the port reduction.

The colour-stabilizer backend here is EXHAUSTIVE, for small verification instances.
The polynomial theorem uses Luks's generator-based backend, not this enumerator.
No third-party dependencies are needed.
"""
from itertools import permutations, product


def preserves(arcs, vertices, perm):
    return all(((u, v) in arcs) == ((perm[u], perm[v]) in arcs)
               for u in vertices for v in vertices)


def extend(arcs, old, group):
    """Literal arbitrary-incidence port expansion, then full adjacency filter."""
    old = tuple(sorted(old))
    new = tuple(sorted({u for u, v in arcs if v in old} - set(old)))
    if not new:
        return old, group, {"ports": 0, "preimages": 0, "quotients": 0}
    fibers = {a: tuple((a, b) for b in new if (b, a) in arcs) for a in old}
    ports = tuple(p for a in old for p in fibers[a])
    assert {b for _, b in ports} == set(new)
    expanded = tuple(sorted(old + new))
    output = set()
    stats = {"ports": len(ports), "preimages": 0, "quotients": 0}
    for image in group:
        g = dict(zip(old, image))
        if any(len(fibers[a]) != len(fibers[g[a]]) for a in old):
            continue
        choices = [tuple(permutations(fibers[g[a]])) for a in old]
        for selected in product(*choices):
            portmap = dict(zip(ports, (p for row in selected for p in row)))
            stats["preimages"] += 1
            target = {}
            consistent = True
            for p, q in portmap.items():
                b, image_b = p[1], q[1]
                if b in target and target[b] != image_b:
                    consistent = False
                    break
                target[b] = image_b
            if not consistent or len(set(target.values())) != len(new):
                continue
            stats["quotients"] += 1
            f = g | target
            if preserves(arcs, expanded, f):
                output.add(tuple(f[v] for v in expanded))
    return expanded, tuple(sorted(output)), stats


def automorphisms(n, arcs, anchors, initial=None, inspect=None):
    """All extensions of the permitted initial anchor group."""
    arcs = frozenset(arcs)
    old = tuple(sorted(anchors))
    if initial is None:
        initial = (old,)
    group = tuple(p for p in initial if preserves(arcs, old, dict(zip(old, p))))
    history = []
    while True:
        if inspect:
            inspect(old, group)
        expanded, new_group, stats = extend(arcs, old, group)
        history.append(stats)
        if expanded == old:
            if len(old) != n:
                raise ValueError("Some vertices have no directed path to an anchor")
            return group, history
        old, group = expanded, new_group


def isomorphisms(n1, arcs1, labels1, n2, arcs2, labels2):
    """Return a witness or None, using simultaneous labelled-anchor swapping."""
    if n1 != n2 or set(labels1.values()) != set(labels2.values()):
        return None
    assert len(set(labels1.values())) == len(labels1)
    assert len(set(labels2.values())) == len(labels2)
    arcs = set(arcs1) | {(u + n1, v + n1) for u, v in arcs2}
    inv2 = {label: v + n1 for v, label in labels2.items()}
    swap = {}
    for v, label in labels1.items():
        w = inv2[label]
        swap[v], swap[w] = w, v
    anchors = tuple(sorted(swap))
    if not anchors:
        return {} if n1 == 0 else None
    initial = (anchors, tuple(swap[v] for v in anchors))
    group, _ = automorphisms(n1 + n2, arcs, anchors, initial)
    for p in group:
        if p[anchors[0]] != anchors[0]:
            witness = {v: p[v] - n1 for v in range(n1)}
            assert all(0 <= w < n2 for w in witness.values())
            assert {(witness[u], witness[v]) for u, v in arcs1} == set(arcs2)
            assert all(labels2[witness[v]] == label for v, label in labels1.items())
            return witness
    return None
