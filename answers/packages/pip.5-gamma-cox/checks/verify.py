"""Exact one-letter PIP checks using rational survival probabilities."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb, factorial, prod


def multiply(left, right):
    result = [F(0)] * (len(left) + len(right) - 1)
    for i, first in enumerate(left):
        for j, second in enumerate(right):
            result[i + j] += first * second
    return result


def check_tree(parents):
    vertices = range(len(parents))
    children = [[w for w in vertices if parents[w] == v] for v in vertices]
    d = [F(1)] + [F(1 + v % 3, 4 + v % 2) for v in vertices if v]
    a = [F(1)] + [1 - d[v] for v in vertices if v]  # Unit deletion rate.
    q = [F(0) for _ in vertices]
    for v in reversed(vertices):
        if children[v]:
            q[v] = prod(1 - d[w] + d[w] * q[w] for w in children[v])
    s = [F(0)] + [d[v] * prod(1 - d[w] + d[w] * q[w]
                              for w in children[parents[v]] if w != v)
                  for v in vertices if v]

    @cache
    def support(v):
        """Enumerate surviving leaf sets starting with a live character at v."""
        if not children[v]:
            return {1 << v: F(1)}
        distribution = {0: F(1)}
        for w in children[v]:
            new = defaultdict(F)
            for left, p_left in distribution.items():
                new[left] += p_left * (1 - d[w])
                for right, p_right in support(w).items():
                    new[left | right] += p_left * d[w] * p_right
            distribution = new
        return distribution

    shapes = [1 + v % 3 for v in vertices]
    rates = [F(v + 2) for v in vertices]
    u = [a[v] * (1 - q[v]) for v in vertices]
    assert all(sum(support(v).values()) == 1 and
               u[v] == sum(a[v] * p for mask, p in support(v).items() if mask)
               for v in vertices)
    tilt = prod((rates[v] / (rates[v] + u[v])) ** shapes[v] for v in vertices)

    @cache
    def moment(v, exponent):
        return prod(shapes[v] + j for j in range(exponent)) / (rates[v] + u[v]) ** exponent

    locations = {}
    weights = {}
    for mask in support(0):
        if not mask:
            continue
        weights[mask] = [a[v] * support(v).get(mask, 0) for v in vertices]
        # Each ancestor that can produce this support contains its MRCA.
        location = max(v for v in vertices if weights[mask][v])
        locations[mask] = location
        for v in vertices:
            arrivals = [F(0)] * len(parents)
            arrivals[0] = F(v == 0)
            for w in vertices[1:]:
                arrivals[w] = a[w] * (w == v) + s[w] * arrivals[parents[w]]
            assert weights[mask][v] == support(location)[mask] * arrivals[location]

    @cache
    def likelihood(columns):
        """Expand every source allocation and integrate its monomial directly."""
        score = F(0)
        for origins in product(vertices, repeat=len(columns)):
            weight = prod(weights[mask][v] for mask, v in zip(columns, origins))
            if weight:
                counts = Counter(origins)
                score += weight * prod(moment(v, k) for v, k in counts.items())
        return score * tilt / factorial(len(columns))

    def pruning(columns):
        counts = Counter(locations[mask] for mask in columns)
        messages = {}
        for v in reversed(vertices):
            h = [F(0)] * counts[v] + [F(1)]
            for w in children[v]:
                h = multiply(h, messages[w])
            messages[v] = [s[v] ** j * sum(h[k] * comb(k, j) * a[v] ** (k - j) *
                                          moment(v, k - j) for k in range(j, len(h)))
                           for j in range(len(h))]
        return (messages[0][0] * tilt / factorial(len(columns)) *
                prod(support(locations[mask])[mask] for mask in columns))

    checked = 0
    for length in range(5):
        for columns in combinations_with_replacement(locations, length):
            assert likelihood(columns) == pruning(columns), (parents, columns)
            checked += 1

    observed = tuple(locations)[:4]
    n = len(observed)
    previous = [F(1)] + [F(0)] * n
    for k in range(1, 5):
        previous = [sum(previous[h] * pruning(observed[h:i]) for h in range(i + 1))
                    for i in range(n + 1)]
        direct = F(0)
        for inner in combinations_with_replacement(range(n + 1), k - 1):
            ends = (0, *inner, n)
            direct += prod(likelihood(observed[h:i]) for h, i in zip(ends, ends[1:]))
        assert previous[n] == direct, (parents, k)
    return checked


if __name__ == "__main__":
    trees = [(-1,), (-1, 0), (-1, 0, 0), (-1, 0, 0, 1, 1), (-1, 0, 0, 0, 2)]
    cases = sum(check_tree(tree) for tree in trees)
    print(f"Checked {cases} ordered column multisets and 20 block sums on five rooted trees.")
