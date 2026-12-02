"""Cross-check streaming SQS against explicit quartet enumeration."""

from fractions import Fraction
from itertools import combinations
from math import comb, inf
from random import Random

from selector import TreeQuartets, select


def brute_tree_display(n, edges, q):
    a, b, c, d = q
    pairs = [(a, b), (a, c), (a, d)]
    for removed in edges:
        adjacent = [[] for _ in range(2 * n + 2)]
        for u, v in edges:
            if (u, v) != removed:
                adjacent[u].append(v)
                adjacent[v].append(u)
        seen = {a}
        pending = [a]
        while pending:
            x = pending.pop()
            for y in adjacent[x]:
                if y not in seen:
                    seen.add(y)
                    pending.append(y)
        separated = tuple(x for x in q if x in seen)
        if len(separated) == 2:
            return pairs.index(separated)
    return None


def exhaustive_winner(distances, displays, infer=None):
    support = [inf] * len(displays)
    for a, b, c, d in combinations(range(len(distances)), 4):
        q = (a, b, c, d)
        level = max(distances[u][v] for u, v in combinations(q, 2))
        if infer is None:
            ab_cd = distances[a][b] + distances[c][d]
            ac_bd = distances[a][c] + distances[b][d]
            ad_bc = distances[a][d] + distances[b][c]
            split = (ab_cd, ac_bd, ad_bc).index(min(ab_cd, ac_bd, ad_bc))
        else:
            split = infer(q)
        for i, display in enumerate(displays):
            if display(q) != split:
                support[i] = min(support[i], level)
    return support.index(max(support))


def random_tree(n, rng):
    edges = [(0, n), (1, n), (2, n)]
    for leaf in range(3, n):
        a, b = edges.pop(rng.randrange(len(edges)))
        internal = n + leaf - 2
        edges.extend(((a, internal), (b, internal), (leaf, internal)))
    return edges


def check_random():
    rng = Random(193)
    for case in range(400):
        n = rng.randrange(4, 11)
        count = rng.randrange(2, 8)
        distances = [[0] * n for _ in range(n)]
        for u, v in combinations(range(n), 2):
            distances[u][v] = distances[v][u] = rng.randrange(5 if case % 2 else 30)
        candidates = [random_tree(n, rng) for _ in range(count - 1)]
        candidates.append([(i, n) for i in range(n)])
        fast = [TreeQuartets(n, edges).display for edges in candidates]
        slow = [
            (lambda q, edges=edges: brute_tree_display(n, edges, q)) for edges in candidates
        ]
        for q in combinations(range(n), 4):
            assert tuple(get(q) for get in fast) == tuple(get(q) for get in slow)
        answer, _ = select(distances, fast)
        assert answer == exhaustive_winner(distances, slow)
    print("400 exact exhaustive comparisons, including multifurcations and repeated distances")


def check_same_level():
    distances = [[0 if u == v else 1 for v in range(5)] for u in range(5)]
    q_first = (0, 1, 2, 3)
    q_second = (0, 1, 2, 4)
    infer = lambda q: 0
    displays = [
        lambda q: int(q == q_first),
        lambda q: int(q == q_second),
    ]
    winner, work = select(distances, displays, infer)
    assert winner == exhaustive_winner(distances, displays, infer) == 0
    assert work.quartets == 2
    print("both first conflicts at a tied diameter select the earlier candidate")


def sparse_family(blocks):
    n = 4 * blocks
    center = n
    candidates = [[], []]
    distances = [[10 if u != v else 0 for v in range(n)] for u in range(n)]
    for i in range(blocks):
        a, b, c, d = range(4 * i, 4 * i + 4)
        left, right, crown = range(n + 3 * i + 1, n + 3 * i + 4)
        scaffold = [(center, crown), (crown, left), (crown, right)]
        candidates[0].extend(scaffold + [(left, a), (left, b), (right, c), (right, d)])
        opposite = [(left, a), (left, c), (right, b), (right, d)]
        matching = [(left, a), (left, b), (right, c), (right, d)]
        candidates[1].extend(scaffold + (opposite if i == blocks - 1 else matching))
        base = 3 if i == blocks - 1 else 1
        for u, v in combinations((a, b, c, d), 2):
            dist = base if (u, v) in ((a, b), (c, d)) else base + 1
            distances[u][v] = distances[v][u] = dist
    return distances, [TreeQuartets(n, edges).display for edges in candidates]


def check_sparse():
    for blocks in (4, 16, 32, 64):
        distances, displays = sparse_family(blocks)
        winner, work = select(distances, displays)
        assert winner == 0
        assert work.edges == 6 * blocks
        assert work.quartets == blocks and work.candidate_queries == 2 * blocks
        print(f"sparse n={len(distances)}: checked {work.quartets} of {comb(len(distances), 4)} quartets")


def check_dense():
    n = 27
    core = n - 3
    rand = Random(271)
    inside = [
        (a if a < core else a + 3, b if b < core else b + 3)
        for a, b in random_tree(core, rand)
    ]
    anchor, neighbor = inside.pop()
    center, left, right = 2 * n - 5, 2 * n - 4, 2 * n - 3
    a, b, c = core, core + 1, core + 2
    common = inside + [(anchor, center), (center, neighbor), (center, left), (left, right)]
    expected = common + [(left, a), (right, b), (right, c)]
    alternative = common + [(left, b), (right, a), (right, c)]
    tree = TreeQuartets(n, expected)
    other = TreeQuartets(n, alternative)
    adjacency = [[] for _ in range(2 * n)]
    for u, v in expected:
        edge_length = Fraction(10) if any(x in (a, b, c) for x in (u, v)) else Fraction(1, n * 3)
        adjacency[u].append((v, edge_length))
        adjacency[v].append((u, edge_length))
    distances = [[Fraction(0)] * n for _ in range(n)]
    for u in range(n):
        pending = [(u, -1, Fraction(0))]
        while pending:
            v, parent, dist = pending.pop()
            if v < n:
                distances[u][v] = dist
            for x, length in adjacency[v]:
                if x != parent:
                    pending.append((x, v, dist + length))
    winner, work = select(distances, [other.display, tree.display])
    assert winner == 1
    assert work.quartets >= comb(core, 4)
    print(f"dense n={n}: at least {comb(core, 4)} short quartets precede the first separator")


if __name__ == "__main__":
    check_random()
    check_same_level()
    check_sparse()
    check_dense()
