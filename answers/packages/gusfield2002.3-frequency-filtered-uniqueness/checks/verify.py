"""Check genotype resolutions, pairings and independent coalescent calculations."""

import json
import random
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb

import coalescent_checks


def matchings(items):
    if not items:
        yield ()
        return
    x = items[0]
    for j in range(1, len(items)):
        y = items[j]
        for rest in matchings(items[1:j] + items[j + 1 :]):
            yield ((x, y),) + rest


def compatible(rows, m):
    return all(
        len({((h >> c) & 1, (h >> d) & 1) for h in rows}) < 4
        for c, d in combinations(range(m), 2)
    )


def rooted(rows, m):
    return compatible((*rows, 0), m)


def genotype(pairs, m):
    return tuple(
        tuple(((a >> c) & 1) + ((b >> c) & 1) for c in range(m)) for a, b in pairs
    )


def solution_counts(n, m, criterion=compatible):
    """Enumerate complete, unordered haplotype pairs, including repeats."""
    possible = list(combinations(range(1 << m), 2)) + [(a, a) for a in range(1 << m)]
    out = defaultdict(int)
    for pairs in product(possible, repeat=n):
        rows = tuple(h for p in pairs for h in p)
        if criterion(rows, m):
            out[genotype(pairs, m)] += 1
    return out


def state_shores(rows, m):
    return {
        frozenset(i for i, h in enumerate(rows) if (h >> c) & 1 == b)
        for c in range(m)
        for b in (0, 1)
    }


def minimal_shores(shores):
    return {a for a in shores if not any(b < a for b in shores)}


def q(n, a):
    if a > n:
        return Fraction(0)
    return Fraction((1 << a) * comb(n, a), comb(2 * n, a))


def hit(a, matching):
    return any(x in a and y in a for x, y in matching)


def check_matrix(rows, m, counts, rooted_counts):
    n, N = len(rows) // 2, len(rows)
    shores = state_shores(rows, m)
    W = minimal_shores(shores)
    assert all(not (a & b) for a, b in combinations(W, 2))
    assert all(any(w <= a for w in W) for a in shores)
    s = min((len(a) for a in shores), default=0)
    assert s * len(W) <= N
    bad, total = 0, 0
    for matching in matchings(tuple(range(N))):
        total += 1
        pairs = tuple((rows[x], rows[y]) for x, y in matching)
        g = genotype(pairs, m)
        unique = counts[g] == 1
        assert counts[g] >= 1
        if rooted(rows, m):
            assert 1 <= rooted_counts[g] <= counts[g]
        both = all(
            any(row[c] == 0 for row in g) and any(row[c] == 2 for row in g)
            for c in range(m)
        )
        if both:
            assert unique
        if all(hit(a, matching) for a in W):
            assert both and unique
        bad += not unique
    actual = Fraction(bad, total)
    exact_bound = sum((q(n, len(a)) for a in W), Fraction(0))
    assert actual <= exact_bound
    if s:
        assert exact_bound <= (N // s) * q(n, s)
    return total


def check_private_pair(rows, m):
    n = len(rows) // 2
    checks = 0
    for i in range(n):
        for c in range(m):
            for d in range(m):
                if c == d:
                    continue
                if {x for x, h in enumerate(rows) if (h >> c) & 1} != {2 * i}:
                    continue
                if not ((rows[2 * i] ^ rows[2 * i + 1]) >> d) & 1:
                    continue
                moved = tuple(
                    (h & ~(1 << c)) | ((1 << c) if x == 2 * i + 1 else 0)
                    for x, h in enumerate(rows)
                )
                assert compatible(moved, m)
                assert not rooted(rows, m) or rooted(moved, m)
                p = tuple(zip(rows[::2], rows[1::2]))
                r = tuple(zip(moved[::2], moved[1::2]))
                assert genotype(p, m) == genotype(r, m)
                assert sorted(p[i]) != sorted(r[i])
                checks += 1
    return checks


def main():
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    formulas = 0
    for n in range(7):
        matches = list(matchings(tuple(range(2 * n))))
        for a in range(2 * n + 1):
            shore = frozenset(range(a))
            observed = Fraction(sum(not hit(shore, M) for M in matches), len(matches))
            assert observed == q(n, a)
            if a <= n:
                p = Fraction(1)
                for i in range(a):
                    p *= 1 - Fraction(i, 2 * n - i)
                assert p == observed
            formulas += 1
    matrices, pairings, private = 0, 0, 0
    for n, m in ((0, 0), (1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3)):
        counts = solution_counts(n, m)
        rooted_counts = solution_counts(n, m, rooted)
        for rows in product(range(1 << m), repeat=2 * n):
            if compatible(rows, m):
                matrices += 1
                pairings += check_matrix(rows, m, counts, rooted_counts)
                private += check_private_pair(rows, m)
    rng = random.Random(200203)
    counts = solution_counts(3, 3)
    rooted_counts = solution_counts(3, 3, rooted)
    sampled = set()
    while len(sampled) < 500:
        rows = tuple(rng.randrange(8) for _ in range(6))
        if compatible(rows, 3):
            sampled.add(rows)
    for rows in sorted(sampled):
        matrices += 1
        pairings += check_matrix(rows, 3, counts, rooted_counts)
        private += check_private_pair(rows, 3)
    examples = []
    for n in (1000, 2000, 3000, 5000):
        s = (n + 9) // 10  # ceil(5% of 2n)
        upper = min(Fraction(1), (2 * n // s) * q(n, s))
        examples.append(
            {
                "individuals": n,
                "minimum_allele_copies": s,
                "failure_upper_bound": float(upper),
            }
        )
    report = {
        "status": "all independent finite checks passed",
        "exact_matching_formulas": formulas,
        "compatible_matrices": matrices,
        "matrix_matching_instances": pairings,
        "private_mutation_relocations": private,
        "coverage": "All small compatible matrices and a seeded selection at n=m=3",
        "phase_space": "All compatible unordered haplotype-pair assignments for each tested n,m",
        "five_percent_examples": examples,
    }
    assert compatible((1, 2, 3, 3), 2) and not rooted((1, 2, 3, 3), 2)
    coalescent_checks.check(
        lambda n, m: solution_counts(n, m, rooted), rooted, genotype
    )
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
