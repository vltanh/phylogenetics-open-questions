"""Exact reference algorithms for binary level-1 binet requests.

Input masks follow increasing taxon pairs. The low bit requests a tree,
the next bit requests a forward reticulation, and the high bit requests
the reverse reticulation. Tables give the full predictions of a plan.
"""

from functools import cache
from itertools import combinations, product
from math import comb


def pairs(n):
    return combinations(range(n), 2)


def compare(u, v):
    if u[0] < v[0] and u[1] < v[1]:
        return 1
    if v[0] < u[0] and v[1] < u[1]:
        return 2
    return 0


def ranked(order):
    return {x: i for i, x in enumerate(order)}


def from_orders(f, g):
    a, b = ranked(f), ranked(g)
    cells = tuple((a[i], b[i]) for i in range(len(f)))
    return tuple(tuple(compare(u, v) for v in cells) for u in cells)


def pull(table, labels):
    return tuple(tuple(table[x][y] for y in labels) for x in labels)


def profile(table):
    return tuple(table[x][y] for x, y in pairs(len(table)))


def value(masks, word):
    return sum(bool(t & (1 << c)) for t, c in zip(masks, word, strict=True))


@cache
def realizations(labels):
    """Generate the split predictions and representing orders independently."""
    if len(labels) == 1:
        leaf_table = {(labels[0], labels[0]): 0}
        return ((leaf_table, labels, labels),)
    out = []
    for size in range(1, len(labels)):
        for left in combinations(labels, size):
            right = tuple(i for i in labels if i not in left)
            for (a, f, g), (b, x, y) in product(realizations(left), realizations(right)):
                for serial in (False, True):
                    calls = a | b
                    for u, v in product(left, right):
                        calls[u, v] = 1 if serial else 0
                        calls[v, u] = 2 if serial else 0
                    out.append((calls, f + x, g + y if serial else y + g))
    return tuple(out)


@cache
def plans(n):
    """One pair of representing orders per distinct realizable table."""
    if n == 0:
        return {(): ((), ())}
    out = {}
    for calls, f, g in realizations(tuple(range(n))):
        table = tuple(tuple(calls[i, j] for j in range(n)) for i in range(n))
        if table != from_orders(f, g):
            raise AssertionError("order comparison differs from split evaluation")
        out[table] = f, g
    return out


def optimum(n, masks):
    return max(value(masks, profile(t)) for t in plans(n))


def digraph(n, masks):
    d = [[0] * n for _ in range(n)]
    for (x, y), t in zip(pairs(n), masks, strict=True):
        d[x][y], d[y][x] = (t >> 1) & 1, (t >> 2) & 1
    return tuple(tuple(row) for row in d)


def net(d, bits, x):
    return sum(d[x][y] - d[y][x] for y, present in enumerate(bits) if present)


def benefit(d, bits):
    return sum(abs(net(d, bits, x)) for x, present in enumerate(bits) if not present)


def conditional(d, prefix):
    """Conditional mean times 2^n at a prefix of fixed membership bits."""
    n = len(d)
    m = len(prefix)
    result = 0
    for x in range(n):
        if x < m and prefix[x]:
            continue
        b = net(d, prefix, x)
        rest = [d[x][y] - d[y][x] for y in range(m, n)]
        q = sum(abs(i) for i in rest)
        offset = b - rest.count(-1)
        total = sum(comb(q, j) * abs(offset + j) for j in range(q + 1))
        result += total << (n - q - int(x >= m))
    return result


@cache
def order_trials(d):
    n = len(d)
    prefix = ()
    for _ in range(n):
        prefix = max((prefix + (b,) for b in (0, 1)), key=lambda a: conditional(d, a))
    tier = [1 if member else (0 if net(d, prefix, x) >= 0 else 2)
            for x, member in enumerate(prefix)]
    orders = []
    for shift, sign in product(range(3), (1, -1)):
        order = sorted(range(n), key=lambda x: ((tier[x] + shift) % 3, sign * x))
        orders.append(tuple(order))
    return prefix, tuple(orders)


def sparse(n, masks):
    """Return the best parallel or rotated series plan."""
    d = digraph(n, masks)
    _, orders = order_trials(d)
    all_tree = tuple(tuple(0 for _ in range(n)) for _ in range(n))
    candidates = [all_tree] + [from_orders(order, order) for order in orders]
    return max(candidates, key=lambda t: value(masks, profile(t)))


def reward(n, masks):
    """Store each request at the increasing pair in its own channel."""
    w = [[[0, 0, 0] for _ in range(n)] for _ in range(n)]
    for (x, y), mask in zip(pairs(n), masks, strict=True):
        w[x][y] = [(mask >> c) & 1 for c in range(3)]
    return w


def bilateral(w, t, x, y, c, d):
    return w[x][y][t[c][d]] + w[y][x][t[d][c]]


def greedy(w, t, samples, labels):
    p, q, s = len(w), len(t), len(samples)
    g = {}
    for x, c in zip(samples, labels, strict=True):
        g.setdefault(x, c)
    a = []
    for x in range(p):
        def weight(c):
            before = sum(bilateral(w, t, x, y, c, a[y]) for y in range(x))
            after = sum(bilateral(w, t, x, y, c, g[y]) for y in samples if y > x)
            return before * s + after * p

        a.append(max(range(q), key=weight))
    return tuple(a)


def board_trials(p, masks, k, s):
    """Run the affine search on a prime sized input with the first s positions."""
    if p < 2 or any(p % d == 0 for d in range(2, p)) or not 1 <= s <= p or k < 1:
        raise ValueError("use a prime p, positive k and sample size in [1,p]")
    w = reward(p, masks)
    for t in plans(k * k):
        for a, b in product(range(p), repeat=2):
            sample = tuple((a * i + b) % p for i in range(s))
            for labels in product(range(k * k), repeat=s):
                yield pull(t, greedy(w, t, sample, labels))


def dense(n, masks, k):
    """Use the proved sample size, enumerating exactly below the cutoff."""
    if k < 1:
        raise ValueError("the board side length must be positive")
    s = 4 * k ** 6
    if n < s:
        return max(plans(n), key=lambda t: value(masks, profile(t)))
    p = next(a for a in range(n, 2 * n + 1) if all(a % d for d in range(2, a)))
    labels = dict(zip(pairs(n), masks, strict=True))
    padded = tuple(labels.get(pair, 0) for pair in pairs(p))
    best = max(board_trials(p, padded, k, s), key=lambda t: value(padded, profile(t)))
    return pull(best, range(n))


def residue_map(p, weights):
    result = []
    for color, weight in enumerate(weights):
        result.extend([color] * int(p * weight))
    if any(c < 0 for c in weights) or sum(weights) > 1:
        raise ValueError("palette weights must be nonnegative and sum to at most one")
    return tuple(result + [None] * (p - len(result)))


def label_at(p, palette, u, v):
    return palette[(u[0] * v[0] + u[1] + v[1]) % p]


def lift_requests(n, p, weights):
    """Generate the thin requests on copies from an increasing-pair table."""
    points = tuple(product(range(p), repeat=2))
    for (x, y), row in weights.items():
        if not 0 <= x < y < n:
            raise ValueError("the input table must use increasing pairs")
        palette = residue_map(p, row)
        for u, v in product(points, repeat=2):
            c = label_at(p, palette, u, v)
            if c is not None:
                yield (x, u), (y, v), c
