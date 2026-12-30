"""Enumerate orientations and simultaneous reversals independently of the rank proofs."""

import sys
from itertools import combinations, pairwise, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from robust import robust


def acyclic(vertices, edges, bits):
    outgoing = {v: [] for v in vertices}
    indegree = {v: 0 for v in vertices}
    for (u, v), reverse in zip(edges, bits):
        if reverse:
            u, v = v, u
        outgoing[u].append(v)
        indegree[v] += 1
    stack = [v for v in vertices if indegree[v] == 0]
    count = 0
    while stack:
        u = stack.pop()
        count += 1
        for v in outgoing[u]:
            indegree[v] -= 1
            if indegree[v] == 0:
                stack.append(v)
    return count == len(vertices)


def bipolar(vertices, edges, bits, s, t):
    incoming, outgoing = set(), set()
    for (u, v), reverse in zip(edges, bits):
        if reverse:
            u, v = v, u
        outgoing.add(u)
        incoming.add(v)
    return (
        s != t and set(vertices) - incoming == {s} and set(vertices) - outgoing == {t}
    )


def safe(vertices, edges, bits, budget, exact=False):
    sizes = [budget] if exact else range(min(budget, len(edges)) + 1)
    for k in sizes:
        for selected in combinations(range(len(edges)), k):
            changed = list(bits)
            for e in selected:
                changed[e] = not changed[e]
            if not acyclic(vertices, edges, changed):
                return False
    return True


def subdivide(vertices, edges, length):
    new_vertices = [("v", v) for v in vertices]
    new_edges = []
    for e, (u, v) in enumerate(edges):
        middle = [("p", e, i) for i in range(1, length)]
        new_vertices.extend(middle)
        path = [("v", u), *middle, ("v", v)]
        new_edges.extend(pairwise(path))
    return new_vertices, new_edges


def oriented(edges, bits):
    return [(v, u) if b else (u, v) for (u, v), b in zip(edges, bits, strict=True)]


def spare(vertices, edges, bits, k):
    for selected in combinations(range(len(edges)), k):
        changed = [b ^ (i in selected) for i, b in enumerate(bits)]
        for e in set(range(len(edges))) - set(selected):
            if not acyclic(
                vertices, edges[:e] + edges[e + 1 :], changed[:e] + changed[e + 1 :]
            ):
                return False
    return True


def nontransitive(arcs):
    for skip, (u, v) in enumerate(arcs):
        seen = {u}
        stack = [u]
        while stack:
            x = stack.pop()
            for i, (src, dst) in enumerate(arcs):
                if i == skip or src != x:
                    continue
                if dst == v:
                    return False
                if dst not in seen:
                    seen.add(dst)
                    stack.append(dst)
    return True


def shape(vertices, edges, length):
    sv, se = subdivide(vertices, edges, length)
    assert len(sv) == len(vertices) + (length - 1) * len(edges)
    assert len(se) == length * len(edges)
    assert len(set(sv)) == len(sv)
    assert all(x != y for x, y in se)
    assert len(set(map(frozenset, se))) == len(se)
    for x in sv:
        degree = sum(x in edge for edge in se)
        assert degree == (2 if x[0] == "p" else sum(x[1] in edge for edge in edges))
    if length % 2 == 0:

        def color(z):
            return z[2] % 2 if z[0] == "p" else 0

        assert all(color(x) != color(y) for x, y in se)
    return sv, se


def check_base(vertices, edges, bits):
    arcs = oriented(edges, bits)
    initial = acyclic(vertices, edges, bits)
    assert safe(vertices, edges, bits, 1) == (initial and nontransitive(arcs))
    for k in range(len(edges) + 2):
        ex = safe(vertices, edges, bits, k, exact=True)
        up = safe(vertices, edges, bits, k)
        assert robust(arcs, k) == ex
        assert robust(arcs, k, exact=False) == up
        if len(vertices) + k <= len(edges):
            assert ex == up
        if len(vertices) + k < len(edges):
            assert spare(vertices, edges, bits, k) == ex


def check_small():
    vertices = list(range(4))
    possible = list(combinations(vertices, 2))
    for m in range(len(possible) + 1):
        for edges in combinations(possible, m):
            for bits in product([False, True], repeat=m):
                check_base(vertices, edges, bits)
            for length in (1, 2, 3):
                if m * length > 9:
                    continue
                sv, se = shape(vertices, edges, length)
                for bits in product([False, True], repeat=m):
                    lifted = [b for b in bits for _ in range(length)]
                    arcs = oriented(se, lifted)
                    assert acyclic(vertices, edges, bits) == acyclic(sv, se, lifted)
                    for budget in range(len(se) + 2):
                        k, r = divmod(budget, length)
                        exact = safe(sv, se, lifted, budget, exact=True)
                        base = (
                            spare(vertices, edges, bits, k)
                            if r
                            else safe(vertices, edges, bits, k, exact=True)
                        )
                        assert exact == base == robust(arcs, budget)
                        assert (
                            safe(sv, se, lifted, budget)
                            == safe(vertices, edges, bits, k)
                            == robust(arcs, budget, exact=False)
                        )
                    if acyclic(vertices, edges, bits):
                        assert safe(sv, se, lifted, length, exact=True) == safe(
                            vertices, edges, bits, 1
                        )
                for bits in product([False, True], repeat=len(se)):
                    coherent = all(
                        bit == bits[length * (i // length)]
                        for i, bit in enumerate(bits)
                    )
                    for s, t in product(vertices, repeat=2):
                        assert bipolar(sv, se, bits, ("v", s), ("v", t)) == (
                            coherent and bipolar(vertices, edges, bits[::length], s, t)
                        )


def check_cubic():
    cube = [(i, i | a) for i in range(8) for a in (1, 2, 4) if not i & a]
    for vertices, edges, expected in [
        (range(4), list(combinations(range(4), 2)), False),
        (range(8), cube, True),
    ]:
        s, t = min(vertices), max(vertices)
        eligible = [
            bits
            for bits in product([False, True], repeat=len(edges))
            if bipolar(vertices, edges, bits, s, t) and acyclic(vertices, edges, bits)
        ]
        accepted = {bits for bits in eligible if nontransitive(oriented(edges, bits))}
        assert bool(accepted) == expected
        for q in range(2, 7):
            for length in {q, 2 * (q // 2)}:
                sv, se = shape(vertices, edges, length)
                passed = set()
                for bits in eligible:
                    lift = tuple(b for b in bits for _ in range(length))
                    assert bipolar(sv, se, lift, ("v", s), ("v", t)) and acyclic(
                        sv, se, lift
                    )
                    arcs = oriented(se, lift)
                    assert robust(arcs, q, exact=False) == (bits in accepted)
                    if robust(arcs, q):
                        passed.add(lift)
                assert len(passed) == len(accepted)
                assert {lift[::length] for lift in passed} == accepted


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check_small()
    check_cubic()
    for m in range(5):
        for edges in product([(0, 0), (0, 1), (1, 0), (1, 1)], repeat=m):
            check_base([0, 1], edges, [False] * m)
    triangle = [(0, 1), (1, 2), (0, 2)]
    assert robust(triangle, 3) and not robust(triangle, 3, exact=False)
    assert robust(triangle, 10**30) and not robust(triangle, 10**30, exact=False)
    _, se = subdivide([0, 1, 2], triangle, 3)
    assert not robust(se, 3)
    # A directed circuit loses every directed cycle on deletion of any edge.
    cycle = [(0, 1), (1, 2), (2, 0)]
    _, se = subdivide([0, 1, 2], cycle, 2)
    assert robust(se, 1) and not robust(se, 0)
    print(
        "PASS exact and bounded reversals, walk search, density, non-transitivity, incidence, bipolarity and cubic lifts"
    )


if __name__ == "__main__":
    main()
