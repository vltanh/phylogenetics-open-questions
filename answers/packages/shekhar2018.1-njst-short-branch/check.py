"""Finite checks for quartet Q scores and a seeded direct Kingman MSC simulation."""
from collections import deque
from itertools import combinations
from math import exp
from random import Random


def quartet_checks():
    pairing = [[None, 0, 1, 2], [0, None, 2, 1], [1, 2, None, 0], [2, 1, 0, None]]
    tested = 0
    for m in range(1, 26):
        for a in range(m + 1):
            for b in range(m - a + 1):
                votes = (a, b, m - a - b)
                dist = [[0 if x == y else 3 * m - votes[pairing[x][y]]
                         for y in range(4)] for x in range(4)]
                for x, y in combinations(range(4), 2):
                    q = 2 * dist[x][y] - sum(dist[x]) - sum(dist[y])
                    assert q == -10 * m - 2 * votes[pairing[x][y]]
                tested += 1
    print(f"Exact quartet comparisons passed for {tested} integer vote profiles.")


def gene_graph(tree, n, branch_length, rng):
    """Combine backward-time coalescents in the populations of a rooted tree."""
    adj = [[] for _ in range(n)]

    def collect(node, root=False):
        if isinstance(node, int):
            return [node]
        active = collect(node[0]) + collect(node[1])
        budget = float("inf") if root else branch_length
        while len(active) > 1:
            k = len(active)
            budget -= rng.expovariate(k * (k - 1) / 2)
            if budget < 0:
                break
            i, j = sorted(rng.sample(range(k), 2), reverse=True)
            x, y = active.pop(i), active.pop(j)
            new = len(adj)
            adj.extend([[x, y]])
            adj[x].append(new)
            adj[y].append(new)
            active.append(new)
        return active

    root, = collect(tree, True)
    a, b = adj.pop()
    assert root == len(adj)
    adj[a].remove(root)
    adj[b].remove(root)
    adj[a].append(b)
    adj[b].append(a)
    assert all(len(v) == (1 if i < n else 3) for i, v in enumerate(adj))
    return adj


def tip_distances(adj, n):
    matrix = []
    for x in range(n):
        q = deque([x])
        d = {x: 0}
        while q:
            v = q.popleft()
            for w in adj[v]:
                if w not in d:
                    d[w] = d[v] + 1
                    q.append(w)
        matrix.append([d[y] for y in range(n)])
    return matrix


def split(clade, n):
    side = tuple(sorted(clade))
    other = tuple(sorted(set(range(n)) - set(clade)))
    return min((side, other), key=lambda s: (len(s), s))


def species_splits(tree, n):
    result = set()

    def tips(t):
        if isinstance(t, int):
            return {t}
        s = tips(t[0]) | tips(t[1])
        if 2 <= len(s) <= n - 2:
            result.add(split(s, n))
        return s

    tips(tree)
    return result


def neighbor_joining(matrix):
    n = len(matrix)
    d = {(i, j): v for i, row in enumerate(matrix) for j, v in enumerate(row)}
    clusters = {i: {i} for i in range(n)}
    result = set()
    new = n
    while len(clusters) > 3:
        ids = list(clusters)
        rows = {i: sum(d[i, j] for j in ids) for i in ids}
        a, b = min(combinations(ids, 2),
                   key=lambda ab: ((len(ids)-2)*d[ab] - rows[ab[0]] - rows[ab[1]], ab))
        merged = clusters.pop(a) | clusters.pop(b)
        result.add(split(merged, n))
        for c in clusters:
            d[new, c] = d[c, new] = (d[a, c] + d[b, c] - d[a, b])/2
        d[new, new] = 0
        clusters[new] = merged
        new += 1
    return result


def simulate(tree, n, f, loci, seed):
    rng = Random(seed)
    totals = [[0] * n for _ in range(n)]
    frequencies = [0] * 3
    for _ in range(loci):
        dist = tip_distances(gene_graph(tree, n, f, rng), n)
        if n == 4:
            mate, = [j for j in range(1, 4) if dist[0][j] == 2]
            frequencies[mate - 1] += 1
        for x, y in combinations(range(n), 2):
            assert 2 <= dist[x][y] <= n - 1
            totals[x][y] += dist[x][y]
            totals[y][x] += dist[x][y]
    expected = species_splits(tree, n)
    # Total edge distances and total internodes differ by one per observation.
    interne = [[v - (loci if x != y else 0) for y, v in enumerate(row)]
               for x, row in enumerate(totals)]
    assert neighbor_joining(totals) == neighbor_joining(interne) == expected
    if n == 4:  # Balanced root merges the two coalescent intervals.
        theory = [1 - 2*exp(-2*f)/3, exp(-2*f)/3, exp(-2*f)/3]
        assert max(abs(k/loci - p) for p, k in zip(theory, frequencies)) < 0.018
    print(f"MSC n={n}, rooted interval={f}, m={loci}: recovered {len(expected)} internal splits.")


if __name__ == "__main__":
    quartet_checks()
    simulate(((0, 1), (2, 3)), 4, 0.16, 16000, 951)
    simulate((((0, 1), 2), ((3, 4), (5, 6))), 7, 0.3, 12000, 952)
    simulate(((((((0, 1), 2), 3), 4), 5), (6, 7)), 8, 0.3, 12000, 953)
