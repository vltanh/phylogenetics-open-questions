"""Independent finite checks for the sharp complete-stall threshold."""
from collections import Counter, defaultdict, deque
from itertools import combinations
from math import comb


SEED = (
    (0, 1, 8), (0, 2, 11), (2, 3, 12), (3, 4, 8),
    (4, 5, 7), (2, 6, 7), (1, 7, 10), (6, 8, 9),
    (5, 9, 12), (9, 10, 11), (4, 11, 13), (1, 12, 13),
)


def shadow(triples):
    edges = set()
    for triple in triples:
        edges.update(combinations(sorted(triple), 2))
    return edges


def triangles_and_candidates(edges):
    neighbors = defaultdict(set)
    for a, b in edges:
        neighbors[a].add(b)
        neighbors[b].add(a)
    triangles, candidates = set(), set()
    for a, b in edges:
        common = neighbors[a] & neighbors[b]
        triangles.update(tuple(sorted((a, b, c))) for c in common)
        candidates.update(combinations(sorted(common), 2))
    return triangles, candidates - edges


def caterpillar(n):
    """Integer leaves and tuple-valued internal vertices."""
    adj = defaultdict(set)

    def connect(x, y):
        adj[x].add(y)
        adj[y].add(x)

    for i in range(1, n - 2):
        connect((i,), (i + 1,))
    for x in range(n):
        connect(x, (min(max(x, 1), n - 2),))
    return adj


def tree_paths(tree, start):
    pred = {start: None}
    queue = deque([start])
    while queue:
        x = queue.popleft()
        for y in tree[x] - pred.keys():
            pred[y] = x
            queue.append(y)

    def path(target):
        ans = set()
        while target is not None:
            ans.add(target)
            target = pred[target]
        return ans

    return path


def check_medians(n, triangles):
    tree = caterpillar(n)
    assert all(len(tree[x]) == (1 if isinstance(x, int) else 3) for x in tree)
    paths = {x: tree_paths(tree, x) for x in range(n)}
    medians = []
    for a, b, c in triangles:
        (median,) = paths[a](b) & paths[a](c) & paths[b](c)
        medians.append(median)
    assert Counter(medians) == Counter((i,) for i in range(1, n - 1))


def check_family(limit):
    triples = list(SEED)
    anchors = deque((6, 0, 3))
    for n in range(14, limit + 1):
        edges = shadow(triples)
        found, candidates = triangles_and_candidates(edges)
        assert found == set(triples) and not candidates
        assert sorted(b for a, b, c in found) == list(range(1, n - 1))
        assert len(edges) == 3 * (n - 2) < comb(n, 2)
        if n in (14, 15, 27, 60, limit):
            check_medians(n, found)
            for edge in edges:
                surviving, _ = triangles_and_candidates(edges - {edge})
                assert len(surviving) == n - 3
        triples.append((anchors[0], n - 1, n))
        anchors.rotate(-1)


def degree_sequences(n):
    """Enumerate feasible degree histograms using the proven square bound."""
    total = 3 * (n - 2)
    budget = (n - 2) * (n + 3) // 2

    def extend(k, first, remaining, squares):
        if not k:
            if not remaining:
                yield ()
            return
        for d in range(first, remaining // k + 1):
            tail = remaining - d
            if d * d > squares or (k > 1 and tail * tail > (k - 1) * (squares - d*d)):
                continue
            for rest in extend(k - 1, d, tail, squares - d*d):
                yield (d,) + rest

    return set(extend(n, 0, total, budget))


def check_lower_bound():
    for n in range(4, 13):
        assert not degree_sequences(n)
    assert degree_sequences(13) == {(2,) * 6 + (3,) * 7}
    profiles = [(a, b, c, 11 - a - b - c) for a in range(12) for b in range(12-a)
                for c in range(12-a-b)]
    high_pairs = [sum(i*(i-1)*count for i, count in enumerate(row)) for row in profiles
                  if sum(i*count for i, count in enumerate(row)) == 21]
    assert min(high_pairs) == 20 > 7 * 2


def check_published_example():
    blocks = 'abe jkl cgh dek gfl bcj ahi aef cdg ijl'.split()
    edges = shadow(blocks)
    found, first = triangles_and_candidates(edges)
    assert found == {tuple(sorted(t)) for t in blocks}
    assert first == {tuple(s) for s in ('bf', 'dh', 'ik')}
    filled = edges | first
    assert len(filled) == 30 < comb(12, 2)
    assert not triangles_and_candidates(filled)[1]


if __name__ == '__main__':
    check_published_example()
    check_lower_bound()
    check_family(200)
    print('Published 12-leaf closure, degree obstructions at 4–13, and all 187 family orders at 14–200 passed.')
    print('Path medians and deletion of each measured cord also checked at five orders.')
