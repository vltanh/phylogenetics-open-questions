"""Projected score-layer frontiers for abstract strings; all scores are integers."""
from heapq import heappush, heappop
from itertools import combinations


def table(a, b, price):
    m, n = len(a), len(b)
    t = [[0] * (n + 1) for _ in range(m + 1)]
    for j in range(1, n + 1):
        t[0][j] = t[0][j - 1] + price(None, b[j - 1])
    for i in range(1, m + 1):
        t[i][0] = t[i - 1][0] + price(a[i - 1], None)
        for j in range(1, n + 1):
            t[i][j] = min(t[i - 1][j] + price(a[i - 1], None),
                          t[i][j - 1] + price(None, b[j - 1]),
                          t[i - 1][j - 1] + price(a[i - 1], b[j - 1]))
    return t


def prepare(words, prices, budget):
    summaries = []
    lower = 0
    for i, j in combinations(range(len(words)), 2):
        p = prices[i, j]
        fwd = table(words[i], words[j], p)
        rev = table(words[i][::-1], words[j][::-1], p)
        low = fwd[-1][-1]
        lower += low
        summaries.append((i, j, fwd, rev, low))
    def allowed(x):
        return all(fwd[x[i]][x[j]] + rev[len(words[i])-x[i]][len(words[j])-x[j]]
                   <= budget - lower + low for i, j, fwd, rev, low in summaries)
    return allowed


def align(words, prices, budget):
    """One best queue entry per (prefix score, diagonal). Returns score, witness, counts.

    None as score certifies that no path costs at most budget. Equal-letter
    runs are scanned directly in this reference implementation.
    """
    k = len(words)
    if k < 2:
        raise ValueError("at least two rows are required")
    end = tuple(map(len, words))
    allowed = prepare(words, prices, budget)
    counts = dict(records=0, rejected=0, covered=0)
    origin = (0,) * k
    if budget < 0 or not allowed(origin):
        return None, [], counts
    def diag(p):
        return tuple(z - p[0] for z in p[1:])
    start = diag(origin)
    layers = {0: {start: (origin, None, 0)}}
    heap = [0]
    parents = {}
    while heap:
        g = heappop(heap)
        entries = layers.pop(g)
        for diagonal, (seed, prev, mask) in entries.items():
            p = seed
            run = 0
            while all(z < n for z, n in zip(p, end)):
                first = words[0][p[0]]
                if any(w[z] != first for z, w in zip(p[1:], words[1:])):
                    break
                p = tuple(z + 1 for z in p)
                run += 1
            node = (g, diagonal)
            parents[node] = (prev, mask, run)
            counts["records"] += 1
            if p == end:
                segments = []
                while node is not None:
                    node, used, length = parents[node]
                    segments.append((used, length))
                pos = list(origin)
                cols = []
                for used, length in reversed(segments):
                    masks = ([used] if used else []) + [(1 << k) - 1] * length
                    for m in masks:
                        col = tuple(w[pos[i]] if m & (1 << i) else None
                                    for i, w in enumerate(words))
                        cols.append(col)
                        for i, a in enumerate(col):
                            pos[i] += a is not None
                return g, cols, counts
            for m in range(1, 1 << k):
                if any(z == end[i] and m & (1 << i) for i, z in enumerate(p)):
                    continue
                col = tuple(words[i][z] if m & (1 << i) else None for i, z in enumerate(p))
                price = sum(d(col[i], col[j]) for (i, j), d in prices.items())
                if price <= 0:
                    raise ValueError("all nonidentity columns must have positive cost")
                future = g + price
                if future > budget:
                    continue
                v = tuple(z + (a is not None) for z, a in zip(p, col))
                if not allowed(v):
                    counts["rejected"] += 1
                    continue
                if future not in layers:
                    layers[future] = {}
                    heappush(heap, future)
                layer = layers[future]
                key = diag(v)
                old = layer.get(key)
                if old is None or v[0] > old[0][0]:
                    layer[key] = (v, node, m)
                if old is not None:
                    counts["covered"] += 1
    return None, [], counts
