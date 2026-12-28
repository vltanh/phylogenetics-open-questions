"""Cross-check binary depth budgets and count equidepth unordered shapes."""
from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb


def add_rows(left, right):
    last = max(len(left), len(right))
    return tuple((left[i] if i < len(left) else 0) +
                 (right[i] if i < len(right) else 0) for i in range(last))


def binary_profiles(limit):
    rows = [set(), {(1,)}]
    for n in range(2, limit + 1):
        rows.append({(1,) + add_rows(a, b)
                     for i in range(1, n // 2 + 1)
                     for a, b in product(rows[i], rows[n-i])})
    return rows


def maximum(n):
    if n == 1:
        return 1
    k = n.bit_length() - 1
    remaining, chosen = max(0, n - k - 2), 0
    for i in range(k-1, -1, -1):
        cost = (1 << (i + 1)) - 1
        if remaining >= cost:
            remaining -= cost
            chosen += 1 << i
    return 2 * max(1 << (k - 1), chosen + 1)


def cost(j):
    k = (j - 1).bit_length()
    return 2 * j + ((1 << k) - j).bit_count()


def inverse(n):
    if n == 1:
        return 1
    lo, hi = 1, n // 2 + 1
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if cost(mid) <= n:
            lo = mid
        else:
            hi = mid
    return 2 * lo


def check_binary(last):
    rows = binary_profiles(last)
    for n in range(1, last + 1):
        assert max(max(t) for t in rows[n]) == maximum(n)
        for h in range(1, n):
            observed = {t[h] for t in rows[n] if h < len(t)}
            admissible = {2*j for j in range(1, min(n//2, 1 << (h-1)) + 1)
                          if 2*j + ((1 << (h-1)) - j).bit_count() <= n}
            assert observed == admissible, (n, h, observed, admissible)
    for n in range(1, 100_001):
        assert maximum(n) == inverse(n)
    return sum(map(len, rows))


def partitions(n, minimum=1):
    if n == 0:
        yield ()
    for x in range(minimum, n+1):
        for tail in partitions(n-x, x):
            yield (x,) + tail


def all_unordered_shapes(limit):
    """All shapes, including trees that fail the equal-depth constraint."""
    shapes = [set(), {()}]
    for n in range(2, limit + 1):
        current = set()
        for part in partitions(n):
            if len(part) < 2:
                continue
            blocks = [list(combinations_with_replacement(shapes[m], count))
                      for m, count in Counter(part).items()]
            current.update(tuple(sorted(t for block in opts for t in block))
                           for opts in product(*blocks))
        shapes.append(current)
    return shapes


def leaf_depths(tree, depth=0):
    if not tree:
        yield depth
    for child in tree:
        yield from leaf_depths(child, depth + 1)


def count_layers(limit):
    """Numerical recurrence grouping each multiset by its child leaf counts."""
    current = [0, 1] + [0] * (limit - 1)
    rows = [current]
    while any(current):
        higher = [0] * (limit + 1)
        for n in range(1, limit + 1):
            for part in partitions(n):
                if len(part) < 2:
                    continue
                choices = 1
                for size, multiplicity in Counter(part).items():
                    choices *= (comb(current[size] + multiplicity - 1, multiplicity)
                                if current[size] else 0)
                higher[n] += choices
        rows.append(higher)
        current = higher
    return rows


def check_general(limit):
    shapes = all_unordered_shapes(limit)
    rows = count_layers(limit)
    for n in range(1, limit+1):
        measured = Counter()
        for t in shapes[n]:
            ds = set(leaf_depths(t))
            if len(ds) == 1:
                measured[ds.pop()] += 1
        assert measured == Counter({h: row[n] for h, row in enumerate(rows) if row[n]})
    return sum(map(len, shapes)), [sum(row[n] for row in rows) for n in range(1, limit + 1)]


if __name__ == '__main__':
    profiles = check_binary(20)
    shapes, counts = check_general(11)
    print(f'{profiles} binary profiles checked through 20 leaves.')
    print('Greedy inversion agrees with binary search through 100,000 leaves.')
    print(f'{shapes} unordered arbitrary shapes enumerated through 11 leaves.')
    print('Counts of arbitrary maximizers for n=1,...,11:', counts)
