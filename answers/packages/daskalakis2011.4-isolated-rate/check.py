"""Check the greedy scan, sign products, and selection on exact finite inputs."""

from fractions import Fraction as F
from itertools import combinations, product
from select_sites import select, fourth_root_ceiling


def trees(n):
    """Generate unrooted binary trees by insertion of the last leaf."""
    if n == 3:
        yield [(-1, i) for i in range(3)]
        return
    for tree in trees(n - 1):
        for j, (a, b) in enumerate(tree):
            v = 2 - n
            yield tree[:j] + tree[j+1:] + [(v, a), (v, b), (v, n-1)]


def paths(tree, n):
    adj = {}
    for j, (a, b) in enumerate(tree):
        adj.setdefault(a, []).append((b, j))
        adj.setdefault(b, []).append((a, j))
    result = {}
    for a in range(n):
        stack = [(a, frozenset())]
        while stack:
            u, edges = stack.pop()
            if u >= 0:
                result[a, u] = edges
            stack.extend((v, edges | {j}) for v, j in adj[u] if j not in edges)
    return result


def geometry():
    for n in range(3, 8):
        for tree in trees(n):
            path = paths(tree, n)
            pairs = list(combinations(range(n), 2))
            core = [x for x in pairs if len(path[x]) <= 4]
            assert 4 * len(core) >= n
            for x, y in combinations(pairs, 2):
                if path[x] & path[y]:
                    d = min(len(path[a, b]) for a in x for b in y)
                    assert 2*d <= len(path[x]) + len(path[y])


def products():
    # Each edge independently flips the sign with probability 1/4.
    n = 5
    tree = next(trees(n))
    path = paths(tree, n)
    pairs = list(combinations(range(n), 2))
    sums = {x: F(0) for x in pairs}
    both = {(x, y): F(0) for x, y in combinations(pairs, 2) if not path[x] & path[y]}
    assert both
    for z in product([-1, 1], repeat=len(tree)):
        mass = F(3**z.count(1), 4**len(z))
        sign = [(-1)**sum(z[e] == -1 for e in path[0, v]) for v in range(n)]
        obs = {(a, b): sign[a]*sign[b] for a, b in pairs}
        for x in pairs:
            assert obs[x] == (-1)**sum(z[e] == -1 for e in path[x])
            sums[x] += mass * obs[x]
        for x, y in both:
            both[x, y] += mass * obs[x] * obs[y]
    assert all(sums[x] == F(1, 2)**len(path[x]) for x in pairs)
    assert all(value == sums[x]*sums[y] for (x, y), value in both.items())


def ordering():
    for n in range(1, 5000):
        d = fourth_root_ceiling(n)
        assert (d-1)**4 < n <= d**4
    # Distinct designated pairs use orthogonal sign columns.
    n = 96
    pilot = [[(-1)**((x & (i//2)).bit_count()) for i in range(n)] for x in range(64)]
    test = [[-1 if (i % 2 and i//2 < flips) else 1 for i in range(n)]
            for flips in (13, 0, 12, 48, 0)]
    pairs, scores, indices = select(pilot, test, "1/2", "1/4")
    assert pairs == [(i, i+1) for i in range(0, n, 2)]
    assert scores == [22, 48, 24, -48, 48]
    assert indices == [1, 2, 4]
    assert select(pilot, [], "1/2", "1/4")[2] == []
    distinct = [row[::2] for row in pilot]
    assert select(distinct, distinct, "1/2", "1/4") == ([], [], [])


if __name__ == "__main__":
    geometry()
    products()
    ordering()
    print("Tree geometry, path moments and selection passed.")
