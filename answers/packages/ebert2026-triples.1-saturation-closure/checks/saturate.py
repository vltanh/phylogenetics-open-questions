"""Compute the LCA relation of Definition 5.11. Taxa are integers 0,...,n-1."""
from collections import defaultdict, deque


def saturate(n, required, forbidden):
    """Input triples (x,y,z) encode xy|z. Return a set of ordered pairs of taxon sets."""
    def labels(t):
        x, y, z = t
        if len({x, y, z}) != 3 or not all(0 <= v < n for v in t):
            raise ValueError(f"Invalid triple {t} for {n} taxa")
        return frozenset([x,y]), frozenset([x,z]), frozenset([y,z])

    if n < 0:
        raise ValueError("The number of taxa must be nonnegative")
    required = [labels(t) for t in required]
    support = sorted({frozenset([v]) for v in range(n)} | {p for t in required for p in t},
                     key=lambda p: tuple(sorted(p)))
    num = {p: i for i, p in enumerate(support)}
    size = len(support)
    waiting = defaultdict(list)
    remaining = []
    heads = []
    for t in forbidden:
        triple = labels(t)
        if not all(p in num for p in triple):
            continue
        a, b, c = map(num.__getitem__, triple)
        k = len(heads)
        heads.append(((b, a), (c, a)))
        remaining.append(4)
        for comparison in ((a, b), (a, c), (b, c), (c, b)):
            waiting[comparison].append(k)

    seen = [bytearray(size) for _ in support]
    seen_leaf = [bytearray(n) for _ in support]
    incident = [[] for _ in range(n)]
    for i, p in enumerate(support):
        for x in p:
            incident[x].append(i)
    queue = deque()

    def add(p, q):
        if not seen[p][q]:
            seen[p][q] = 1
            queue.append((p, q))

    for i in range(size):
        add(i, i)
    for a, b, c in required:
        add(num[a], num[b])
        add(num[a], num[c])
    while queue:
        p, q = queue.popleft()
        for j in range(size):
            if seen[j][p]:
                add(j, q)
            if seen[q][j]:
                add(p, j)
        for x in support[p]:
            if not seen_leaf[q][x]:
                seen_leaf[q][x] = 1
                for j in incident[x]:
                    if all(seen_leaf[q][y] for y in support[j]):
                        add(j, q)
        for k in waiting.pop((p, q), ()):
            remaining[k] -= 1
            if remaining[k] == 0:
                for left, right in heads[k]:
                    add(left, right)
    return {(a, b) for p, a in enumerate(support) for q, b in enumerate(support) if seen[p][q]}
