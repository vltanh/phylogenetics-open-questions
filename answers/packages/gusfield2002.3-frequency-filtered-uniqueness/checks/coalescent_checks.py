"""Exact tests by ordered merger histories and conditional mutation counts."""

from fractions import Fraction as F
from itertools import combinations, product
from math import factorial, prod


def histories(N):
    """Choose all unordered pairs uniformly at each successive merger."""

    def visit(groups, earlier):
        k = len(groups)
        nxt = {**earlier, k: groups}
        if k == 2:
            yield nxt
            return
        for a, b in combinations(groups, 2):
            rest = tuple(t for t in groups if t != a and t != b)
            yield from visit(rest + (a | b,), nxt)

    yield from visit(tuple(1 << i for i in range(N)), {})


def rows_of(N, sites):
    return tuple(
        sum((mask >> i & 1) << j for j, mask in enumerate(sites)) for i in range(N)
    )


def topology(n, catalogue, compatible, genotype):
    N = 2 * n
    total = 0
    seen = {k: [0] * N for k in range(n + 1, N + 1)}
    for tree in histories(N):
        total += 1
        for k, hits in seen.items():
            for A, B in product(tree[k], tree[2]):
                rows = rows_of(N, (A, B))
                assert compatible(rows, 2)
                if A.bit_count() == 1:
                    x = A.bit_length() - 1
                    if ((B >> x) ^ (B >> (x ^ 1))) & 1:
                        hits[x] += 1
                        pairs = tuple(zip(rows[::2], rows[1::2], strict=True))
                        assert catalogue[genotype(pairs, 2)] >= 2
    assert total == factorial(N) * factorial(N - 1) // (2 ** (N - 1))
    for k, v in seen.items():
        for hits in v:
            assert F(hits, 2 * k * total) == F(k + 1, 3 * N * (N - 1))


def fixed_sites(catalogue, compatible, genotype):
    """Nonuniform edge lengths. Exactly average the private-site argument."""
    N = 4
    for tree in histories(N):
        weights = {}
        for k, level in tree.items():
            for A in level:
                weights[A] = weights.get(A, F()) + F(2, k * (k - 1))
        length = sum(weights.values())
        for i in (0, 2):
            waits = [
                sum(x for A, x in weights.items() if A >> i & 1 and not A >> j & 1)
                for j in range(N)
                if i != j
            ]
            assert weights[1 << i] == min(waits)
        for delta in (F(1, 10), F(1, 2), F(3, 2)):
            good = {
                1 << i
                for i in (0, 2)
                if weights[1 << i] >= delta / N
                and sum(
                    x for A, x in weights.items() if A >> i & 1 and not A >> (i + 1) & 1
                )
                >= delta
            }
            misses = F()
            success = F()
            for A, B, C in product(weights, repeat=3):
                row = rows_of(N, (A, B, C))
                assert compatible(row, 3)
                pairs = tuple(zip(row[::2], row[1::2], strict=True))
                prob = weights[A] * weights[B] * weights[C] / (length**3)
                if A not in good:
                    misses += prob
                if catalogue[genotype(pairs, 3)] == 1:
                    success += prob
                    if A in good:
                        x = A.bit_length() - 1
                        assert all((D >> x & 1) == (D >> (x ^ 1) & 1) for D in (B, C))
            assert misses == 1 - sum(weights[A] for A in good) / length
            if good:
                assert success <= misses + (1 - misses) * (1 - delta / length) ** 2


def allocations(n, m):
    def visit(rem, depth):
        if not depth:
            yield (rem,)
            return
        for value in range(rem + 1):
            for head in visit(rem - value, depth - 1):
                yield head + (value,)

    yield from visit(m, 2 * n - 2)


def distribution(n, m, theta):
    """Integrate holding times and compare the tilted and original allocations."""
    N = 2 * n
    normal = F()
    active = F()
    first = F()
    for z in allocations(n, m):
        raw = prod(F(r * theta**j, (theta + r) ** (j + 1)) for r, j in enumerate(z, 1))
        w = prod(((theta + 1) / (theta + r)) ** j for r, j in enumerate(z, 1))
        common = prod(r / (theta + r) for r in range(1, N)) * (theta / (theta + 1)) ** m
        assert raw == w * common
        normal += w
        if z[0] and any(z[n - 1 :]):
            active += w
        first += sum(z[1:]) * w
    harmonic = sum(F(1, i) for i in range(1, N - 1))
    assert first <= (theta + 1) * harmonic * normal
    assert active * 3 >= normal * (1 - 2 * (theta + 1) * harmonic / m)


def check(solution_counts, compatible, genotype):
    for n in (2, 3):
        topology(n, solution_counts(n, 2), compatible, genotype)
    fixed_sites(solution_counts(2, 3), compatible, genotype)
    for n, m, theta in product((2, 3, 4), range(2, 8), (F(1, 2), F(1), F(2))):
        distribution(n, m, theta)
    for n, m, theta in ((2, 60, F(1)), (3, 20, F(1, 3))):
        distribution(n, m, theta)
    print(
        "PASS merger histories, clade lengths, site placement and Poisson conditioning"
    )
