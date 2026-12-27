"""Calculate the marked-kernel walk identities and synchronize scrambled ends."""

from itertools import product
from math import inf
from random import Random


def powers(neighbors, horizon):
    n = len(neighbors)
    matrices = [[[int(i == j) for j in range(n)] for i in range(n)]]
    for _ in range(horizon):
        prev = matrices[-1]
        matrices.append([[sum(prev[k][j] for k in nbrs) for j in range(n)]
                         for nbrs in neighbors])
    return matrices


def compute(forest, pin):
    v, m = len(forest), len(pin)
    graph = [list(ns) for ns in forest] + [[] for _ in pin]
    for i, pair in enumerate(pin):
        for x in pair:
            graph[v+i].append(x)
            graph[x].append(v+i)
    # The Cayley-Hamilton recurrence bounds the first discrepancy in a walk row.
    horizon = v + m
    raw = powers(graph, horizon + 1)
    expected = powers(forest, horizon)
    points = sorted({u for pair in pin for u in pair})
    recovered = {}
    for x in points:
        hit = {}
        for n in range(horizon + 1):
            def cost(y, k):
                return sum(hit[t, j] * raw[k-1-t][v+j][y] for t in range(n) for j in range(m))

            for i, (a, b) in enumerate(pin):
                hit[n, i] = raw[n+1][x][v+i] - cost(v+i, n+1)
                assert hit[n, i] == expected[n][x][a] + expected[n][x][b]
            for y in points:
                killed = raw[n][x][y] - cost(y, n)
                assert killed == expected[n][x][y]
                if killed:
                    recovered.setdefault((x, y), n)

    def signature(i, b):
        return tuple(raw[n][pin[i][b]][v+j] for j in range(m) for n in range(horizon))

    def dist(i, b, j, c):
        return recovered.get((pin[i][b], pin[j][c]), inf)

    return signature, dist


def verify(forest, pin, rng, intrinsic=()):
    sig, dist = compute(forest, pin)
    ix, bits = range(len(pin)), range(2)
    flex = {i for i in ix if i not in intrinsic and sig(i, 0) == sig(i, 1)}
    assert flex
    active = {i: {j for j in ix if any(dist(i, 0, j, b) != dist(i, 1, j, b)
                                       for b in bits)} for i in flex}
    for i, j in product(flex, repeat=2):
        for b, c in product(bits, repeat=2):
            assert dist(i, b, j, c) == dist(i, 1-b, j, 1-c)
        if j in active[i]:
            assert active[i] == active[j]
    for _ in range(32):
        flip = {i: rng.randrange(2) for i in ix}
        fixed = {}
        for i in ix:
            if i in intrinsic:
                fixed[i] = flip[i]
            elif i not in flex:
                fixed[i] = int(sig(i, 0) != sig(i, flip[i]))

        def fits(i, j, u, w):
            return all(dist(i, b, j, c) == dist(i, b ^ flip[i] ^ u, j, c ^ flip[j] ^ w)
                       for b, c in product(bits, repeat=2))

        orientation = fixed.copy()
        for i in flex:
            anchor = min(active[i], key=lambda j: (j in flex, j))
            solutions = [u for u in bits if fits(i, anchor, u, fixed.get(anchor, 0))]
            assert len(solutions) == 1
            orientation[i] = solutions[0]
        assert all(fits(i, j, orientation[i], orientation[j]) for i, j in product(ix, repeat=2))


def trees(connected):
    # A pair of reflected layers. Every free degree-one vertex carries a complete
    # bipartite incidence pattern to its counterpart cherry.
    edges = [(0, 1), (0, 2), (1, 3), (2, 4), (2, 5), (3, 6), (3, 7)]
    if connected:
        edges[0:1] = [(0, 8), (8, 1)]
    offset = 9 if connected else 8
    forest = [[] for _ in range(2*offset)]
    edges += [(u+offset, v+offset) for u, v in edges]
    if connected:
        edges.append((8, 8+offset))
    for u, v in edges:
        forest[u].append(v)
        forest[v].append(u)
    pin = [(0, offset), (1, offset+1)]
    for start in (4, 6):
        pin.extend((start+a, start+b+offset) for a, b in product(range(2), repeat=2))
    assert all(len(ns) + sum(i in p for p in pin) == 3 for i, ns in enumerate(forest))
    return forest, pin


def subdivide(forest):
    # Anonymous midpoints remain in the forest when a marked midpoint is deleted.
    graph = [[] for _ in forest]
    for x, ns in enumerate(forest):
        for y in ns:
            if x < y:
                z = len(graph)
                graph.append([x, y])
                graph[x].append(z)
                graph[y].append(z)
    return graph


def run():
    rng = Random(1869)
    for connected in (False, True):
        g, pin = trees(connected)
        verify(g, pin, rng)
        verify(subdivide(g), pin, rng, intrinsic={0})
    verify([[1], [0], [3], [2]], [(0, 2), (1, 3)], rng)
    print("PASS first hits, disconnected components, equal walk signatures and endpoint alignment")


if __name__ == "__main__":
    run()
