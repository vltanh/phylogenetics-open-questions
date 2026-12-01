"""Independent exhaustive verification of the normalized quadratic lower-bound family."""

from collections import Counter
from itertools import combinations
from math import comb


def votes(red, blue):
    taxa = list(range(red + blue))
    x, y = -2, -1
    rows = []
    for a, b in combinations(taxa, 2):
        if (a < red) != (b < red):
            rows.append((x, y, a, b))
        else:
            rows.extend(((x, a, b, y), (x, b, a, y)))
    return rows


def insert(t, x):
    yield (t, x)
    if isinstance(t, tuple):
        a, b = t
        for s in insert(a, x):
            yield s, b
        for s in insert(b, x):
            yield a, s


def trees(n):
    shapes = [-1]
    for v in range(n):
        shapes = [s for t in shapes for s in insert(t, v)]
    return [(-2, s) for s in shapes]


def distances(t):
    paths = {}
    def visit(v, p):
        if isinstance(v, tuple):
            visit(v[0], p + '0')
            visit(v[1], p + '1')
        else:
            paths[v] = p
    visit(t, '')
    d = {}
    for a, b in combinations(paths, 2):
        x, y = paths[a], paths[b]
        i = next((j for j, (u, v) in enumerate(zip(x, y)) if u != v), min(len(x), len(y)))
        d[a, b] = d[b, a] = len(x) + len(y) - 2*i
    return d


def main():
    checked = 0
    for n in range(2, 7):
        cases = [(r, n-r, votes(r, n-r)) for r in range(n+1)]
        maxima = [-1]*len(cases)
        for t in trees(n):
            d = distances(t)
            for i, (r, b, rows) in enumerate(cases):
                score = sum(d[a, u] + d[v, w] < d[a, v] + d[u, w] for a, u, v, w in rows)
                # Offset along the anchor path, read from three graph distances.
                balance = Counter()
                for a in range(n):
                    offset = d[-2, a] - d[-1, a]
                    balance[offset] += 1 if a < r else -1
                assert 2*score == r*r + b*b - sum(t*t for t in balance.values())
                maxima[i] = max(maxima[i], score)
                checked += 1
        for v, (r,b,rows) in zip(maxima,cases):
            assert 2*v == r*r + b*b - abs(r-b)
    for j in range(1, 101):
        r, k = 3*j, 2*j+1
        m = r*r + 4*comb(r, 2)
        assert m == 27*j*j - 6*j >= k*k
        assert comb(2*r,2) == 18*j*j-3*j
        assert 3*r*r < m+3*k
    print(f"{checked:,} tree/colour-count cases, all maxima, and 100 quadratic NO instances passed.")


if __name__ == '__main__':
    main()
