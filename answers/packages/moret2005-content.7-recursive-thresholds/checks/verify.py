"""Finite tests of the local thresholds, recursive states, and DCM2 example."""

from functools import cache
from itertools import combinations
from math import comb, inf
from random import Random


def connect(graph, a, b, weight):
    graph.setdefault(a, {})[b] = weight
    graph.setdefault(b, {})[a] = weight


def disconnect(graph, a, b):
    del graph[a][b]
    del graph[b][a]


def edges(graph):
    return [(a, b, w) for a in graph for b, w in graph[a].items() if a < b]


def distances_from(graph, origin, avoid=None):
    pending = [(origin, avoid, 0)]
    result = {}
    while pending:
        a, parent, distance = pending.pop()
        result[a] = distance
        pending.extend((b, a, distance + w) for b, w in graph[a].items() if b != parent)
    return result


def distance_matrix(graph, labels):
    return {a: distances_from(graph, a) for a in labels}


def restrict(graph, labels):
    keep = {a: dict(edges) for a, edges in graph.items()}
    while True:
        a = next((a for a in keep if a not in labels and len(keep[a]) <= 2), None)
        if a is None:
            return keep
        neighbors = list(keep[a].items())
        for b, _ in neighbors:
            disconnect(keep, a, b)
        del keep[a]
        if len(neighbors) == 2:
            (p, x), (q, y) = neighbors
            connect(keep, p, q, x + y)


def representatives(graph, labels):
    for a, b, _ in edges(graph):
        if len(graph[a]) != 3 or len(graph[b]) != 3:
            continue
        groups = [distances_from(graph, v, u) for u, opposite in [(a, b), (b, a)]
                  for v in graph[u] if v != opposite]
        yield frozenset(min((d[x], x) for x in labels if x in d)[1] for d in groups)


def diameter(d, labels):
    return max((d[a][b] for a, b in combinations(labels, 2)), default=0)


def witness_radius(graph, d, labels):
    return max((diameter(d, q) for q in representatives(restrict(graph, labels), labels)),
               default=0)


def all_subsets(S):
    return [frozenset(seq) for length in range(1, len(S) + 1)
            for seq in combinations(S, length)]


def balls(d, S):
    return {frozenset({a}) for a in S} | {
        frozenset(x for x in S if max(d[a][x], d[b][x]) <= d[a][b])
        for a, b in combinations(S, 2)
    }


def maximal(sets):
    return frozenset(S for S in sets if all(not S < T for T in sets))


def cliques(d, S, q):
    return maximal({A for A in balls(d, S) if diameter(d, A) <= q})


def schedule_check(graph, S):
    d = distance_matrix(graph, S)
    states = balls(d, S)
    seen = set()
    pending = [S]
    while pending:
        X = pending.pop()
        if X in seen:
            continue
        seen.add(X)
        assert X in states
        for q in sorted({d[a][b] for a, b in combinations(X, 2)} | {0}):
            actual = maximal({A for A in all_subsets(X) if diameter(d, A) <= q})
            assert cliques(d, X, q) == actual
            pending.extend(C for C in actual if C < X)
    assert len(states) <= len(S) + comb(len(S), 2)

    @cache
    def direct(X, cap):
        if len(X) <= cap:
            return 0
        correct = witness_radius(graph, d, X)
        levels = {d[a][b] for a, b in combinations(X, 2)}
        return 1 + min((max(direct(A, cap) for A in
                            maximal({Y for Y in all_subsets(X) if diameter(d, Y) <= q}))
                        for q in levels if correct <= q < diameter(d, X)), default=inf)

    for cap in (4, 5):
        H = {}
        for X in sorted(states, key=len):
            correct = witness_radius(graph, d, X) if len(X) > cap else 0
            levels = {d[a][b] for a, b in combinations(X, 2)}
            H[X] = 0 if len(X) <= cap else (
                1 + min((max(H[A] for A in cliques(d, X, q))
                         for q in levels if correct <= q < diameter(d, X)), default=inf)
            )
        assert H[S] == direct(S, cap)
    return len(seen)


def random_tree(generator, n):
    graph = {}
    for a in range(3):
        connect(graph, -1, a, generator.randrange(1, 7))
    for a in range(3, n):
        u, v, _ = generator.choice(edges(graph))
        internal = min(graph) - 1
        disconnect(graph, u, v)
        for b in (u, v, a):
            connect(graph, b, internal, generator.randrange(1, 7))
    return graph


def caterpillar(positions, M, expand=()):
    graph = {}
    spine = {p: i - len(set(positions)) for i, p in enumerate(sorted(set(positions)))}
    for a, b in zip(sorted(spine), sorted(spine)[1:]):
        connect(graph, spine[a], spine[b], b-a)
    groups = []
    leaf = 0
    next_inner = min(spine.values()) - 1
    for i, p in enumerate(positions):
        if i not in expand:
            connect(graph, leaf, spine[p], M)
            groups.append({leaf})
            leaf += 1
            continue
        a, b = next_inner, next_inner - 1
        next_inner -= 2
        connect(graph, spine[p], a, 1)
        connect(graph, a, leaf, M-1)
        connect(graph, a, b, 1)
        connect(graph, b, leaf+1, M-2)
        connect(graph, b, leaf+2, M-2)
        groups.append({leaf, leaf+1, leaf+2})
        leaf += 3
    return graph, groups


def check_ratios():
    for k in (5, 6, 14, 20):
        m, M = k, 10000
        L = m + 4
        positions = [0, *range(m), m - 1 + L, m - 1 + L]
        graph, groups = caterpillar(positions, M)
        S = frozenset().union(*groups)
        C = frozenset().union(*groups[:-2])
        d = distance_matrix(graph, S)
        r = witness_radius(graph, d, S)
        assert r == 2*M+L+2
        assert max(map(len, cliques(d, C, 2*M+3))) <= k
        assert witness_radius(graph, d, C) <= 2*M+3
        for q in sorted({d[a][b] for a, b in combinations(S, 2)}):
            if r <= q < diameter(d, S):
                assert C in cliques(d, S, q)
        assert 2 * M / diameter(d, S) > 0.99


def components(d, labels, q):
    pending = set(labels)
    out = []
    while pending:
        stack = [pending.pop()]
        comp = set(stack)
        while stack:
            a = stack.pop()
            adj = {b for b in pending if d[a][b] <= q}
            comp.update(adj)
            pending.difference_update(adj)
            stack.extend(adj)
        out.append(comp)
    return out


def check_dcm2():
    positions = (4, 4, 6, 48, 57, 133, 134, 188, 188)
    M = 5
    graph, groups = caterpillar(positions, M, expand=(0, 1, 2, 3))
    S = frozenset().union(*groups)
    d = distance_matrix(graph, S)
    short = list(representatives(graph, S))
    previous_connected = [q for q in {d[a][b] for a, b in combinations(S, 2)}
                          if q < 2*M+77 and len(components(d, S, q)) == 1]
    assert previous_connected == [2*M+76]
    for q, size, correct in [(76, 14, False), (77, 15, True), (85, 14, True)]:
        actual_q = 2*M+q
        sizes = []
        for X in cliques(d, S, actual_q):
            parts = components(d, S-X, actual_q)
            if len(parts) < 2:
                continue
            children = [A | X for A in parts]
            sizes.append((max(map(len, children)),
                          all(any(t <= C for C in children) for t in short)))
        assert min(sizes) == (size, correct)


def inversion(sequence, i, j):
    return sequence[:i] + tuple(-x for x in reversed(sequence[i:j])) + sequence[j:]


def adjacencies(sequence):
    left = [2*x - 1 if x > 0 else -2*x for x in sequence]
    right = [2*x if x > 0 else -2*x - 1 for x in sequence]
    return {frozenset((r, l)) for r, l in zip(right, left[1:] + left[:1])}


def check_guarded_embedding(graph, labels):
    markers = {}
    count = 0
    for a, b, weight in edges(graph):
        markers[a, b] = set(range(count, count+weight))
        count += weight
    genomes = {}
    for u in labels:
        route = []
        pending = [(min(graph), None, [])]
        while pending:
            a, parent, route = pending.pop()
            if a == u:
                break
            pending += [(b, a, route+[tuple(sorted((a, b)))]) for b in graph[a] if b != parent]
        active = set().union(*(markers[e] for e in route))
        genomes[u] = tuple(x for i in range(count)
                           for x in ((-1 if i in active else 1)*(2*i+1), 2*i+2))
    d = distance_matrix(graph, labels)
    for a, b in combinations(labels, 2):
        first = genomes[a]
        second = genomes[b]
        assert len(adjacencies(first) - adjacencies(second)) == 2*d[a][b]
        for i, j in combinations(range(len(first)+1), 2):
            assert len(adjacencies(first) - adjacencies(inversion(first, i, j))) <= 2


if __name__ == "__main__":
    rng = Random(1231)
    total_states = 0
    for n in range(4, 9):
        for _ in range(16):
            graph = random_tree(rng, n)
            total_states += schedule_check(graph, frozenset(range(n)))
    check_ratios()
    check_dcm2()
    check_guarded_embedding(random_tree(rng, 6), frozenset(range(6)))
    print(f"Checked {total_states} recursive states, exact clique scans and recurrences, "
          "the ratio family, the DCM2 stopping example, and the inversion embedding.")
