"""Exact rational calculations with an optional Markov chain check.

Rankings list merger clades from youngest to oldest. Taxon i is bit 2**i.
The implementation enumerates ranked histories directly and derives all rates
from population membership. It does not read the Lean probability polynomials.
"""

import argparse
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, log, prod

LEFT = (24, 3, 7, 31)
RIGHT = (3, 24, 28, 31)
WITNESS = (F(999, 1000), F(999, 1000), F(9, 10))


def lineages(ranking, n):
    current = [1 << i for i in range(n)]
    result = [current[:]]
    for clade in ranking:
        children = [a for a in current if a & clade == a]
        assert len(children) == 2 and children[0] | children[1] == clade
        current = [a for a in current if a not in children] + [clade]
        result.append(current[:])
    return result


def rankings(n):
    if n == 0:
        return []

    def walk(current, prefix):
        if len(current) == 1:
            yield tuple(prefix)
            return
        for a, b in combinations(current, 2):
            yield from walk(
                [c for c in current if c not in (a, b)] + [a | b], prefix + [a | b]
            )

    return list(walk([1 << i for i in range(n)], []))


def polynomial(species, gene, n):
    """Finite spectral formula, in x_e = exp(-interval_e)."""
    count = max(n - 2, 0)
    ss, gs = lineages(species, n), lineages(gene, n)
    state = [{} for _ in range(n)]
    state[0][(0,) * count] = F(1)
    for e in range(count):
        populations = ss[e + 1]
        rates, can_merge = [], []
        for j, current in enumerate(gs):
            amounts = [sum(a & b == a for a in current) for b in populations]
            valid = sum(amounts) == len(current)
            rates.append(sum(comb(k, 2) for k in amounts) if valid else None)
            can_merge.append(
                valid and j < n - 1 and any(gene[j] & b == gene[j] for b in populations)
            )
        updated = [defaultdict(F) for _ in range(n)]
        for j in range(n):
            if not state[j] or rates[j] is None:
                continue
            for k in range(j, n):
                if k > j and not can_merge[k - 1]:
                    break
                path = rates[j : k + 1]
                assert len(path) == len(set(path)), "Repeated holding rates"
                for q in path:
                    coefficient = F(1, prod(r - q for r in path if r != q))
                    for powers, weight in state[j].items():
                        powers = list(powers)
                        powers[e] += q
                        updated[k][tuple(powers)] += weight * coefficient
        state = updated
    result = defaultdict(F)
    for j in range(n):
        root_weight = F(1, prod(comb(k, 2) for k in range(2, n - j + 1)))
        for powers, weight in state[j].items():
            result[powers] += root_weight * weight
    return {p: c for p, c in result.items() if c}


def add(p, q, scale=F(1)):
    r = defaultdict(F, p)
    for a, c in q.items():
        r[a] += scale * c
    return {a: c for a, c in r.items() if c}


def evaluate(p, x):
    return sum(c * prod(t**e for t, e in zip(x, powers)) for powers, c in p.items())


def small_certificate(p):
    """An exact tensor Bernstein certificate, bidegree (1,3)."""
    p = {tuple(a) + (0,) * (2 - len(a)): c for a, c in p.items()}
    rebuilt = defaultdict(F)
    for i, j in product(range(2), range(4)):
        b = sum(
            c * F(comb(i, a), comb(1, a)) * F(comb(j, d), comb(3, d))
            for (a, d), c in p.items()
            if a <= i and d <= j
        )
        assert b >= 0, (p, i, j, b)
        for aa, dd in product(range(1 - i + 1), range(3 - j + 1)):
            rebuilt[i + aa, j + dd] += (
                b
                * comb(1, i)
                * comb(3, j)
                * comb(1 - i, aa)
                * comb(3 - j, dd)
                * (-1) ** (aa + dd)
            )
    assert p == {a: c for a, c in rebuilt.items() if c}


def check_exact():
    expected_self = {
        (1, 2, 4): F(-4, 180),
        (1, 2, 1): F(-20, 180),
        (1, 2, 0): F(45, 180),
        (1, 0, 1): F(60, 180),
        (1, 0, 0): F(-90, 180),
        (0, 1, 3): F(10, 180),
        (0, 1, 1): F(60, 180),
        (0, 1, 0): F(-120, 180),
        (0, 0, 1): F(-120, 180),
        (0, 0, 0): F(180, 180),
    }
    expected_cross = {
        (1, 2, 4): F(6, 180),
        (1, 2, 2): F(25, 180),
        (1, 2, 1): F(-10, 180),
        (1, 1, 2): F(-50, 180),
        (1, 0, 1): F(30, 180),
    }
    assert polynomial(LEFT, LEFT, 5) == polynomial(RIGHT, RIGHT, 5) == expected_self
    assert polynomial(LEFT, RIGHT, 5) == polynomial(RIGHT, LEFT, 5) == expected_cross
    diagonal = evaluate(expected_self, WITNESS)
    off_diagonal = evaluate(expected_cross, WITNESS)
    assert diagonal == F(468682306229, 50000000000000)
    assert off_diagonal == F(941691802563, 100000000000000)
    assert off_diagonal - diagonal == F(865438021, 20000000000000) > 0
    print("Self probability:", diagonal, float(diagonal))
    print("Cross probability:", off_diagonal, float(off_diagonal))
    print(
        "Strict reciprocal margin:",
        off_diagonal - diagonal,
        float(off_diagonal - diagonal),
    )
    all_five = rankings(5)
    assert len(set(all_five)) == len(all_five) == 180
    for s in (LEFT, RIGHT):
        total = {}
        for g in all_five:
            total = add(total, polynomial(s, g, 5))
        assert total == {(0, 0, 0): F(1)}, total
    print("Symbolic normalization passed.")
    count = 0
    for n in range(1, 5):
        rs = rankings(n)
        assert len(rs) == prod(comb(k, 2) for k in range(2, n + 1))
        for s in rs:
            matching = polynomial(s, s, n)
            for g in rs:
                small_certificate(add(matching, polynomial(s, g, n), -1))
                count += 1
    assert count == 335
    print("The exact lower-bound Bernstein certificates passed.")
    # At x=y=1 the polynomial is (z-1)^2(2z^2+2z-3)/36.
    difference = add(expected_cross, expected_self, -1)
    collapsed = defaultdict(F)
    for powers, c in difference.items():
        collapsed[powers[2]] += c
    assert {e: c for e, c in collapsed.items() if c} == {
        0: F(-1, 12),
        1: F(2, 9),
        2: F(-5, 36),
        3: F(-1, 18),
        4: F(1, 18),
    }
    print("Collapsed boundary factorization checked coefficient by coefficient.")


def check_full_ctmc():
    """Build the independent full-history generator using SciPy and NumPy."""
    import numpy as np
    from scipy.sparse import lil_matrix
    from scipy.sparse.linalg import expm_multiply

    n = 5
    rs = rankings(n)
    prefixes = sorted({r[:k] for r in rs for k in range(n)}, key=lambda h: (len(h), h))
    index = {h: i for i, h in enumerate(prefixes)}
    assert len(prefixes) == 431
    for species, other in ((LEFT, RIGHT), (RIGHT, LEFT)):
        p = np.zeros(len(prefixes))
        p[index[()]] = 1
        for e, x in enumerate(WITNESS):
            pops = lineages(species, n)[e + 1]
            q = lil_matrix((len(prefixes), len(prefixes)))
            for h, i in index.items():
                current = lineages(h, n)[-1]
                if not all(any(a & b == a for b in pops) for a in current):
                    continue
                for a, b in combinations(current, 2):
                    c = a | b
                    if any(c & pop == c for pop in pops):
                        q[i, index[h + (c,)]] += 1
                        q[i, i] -= 1
            p = expm_multiply(-log(float(x)) * q.T.tocsr(), p)
        for length in range(n - 1):
            for h, i in index.items():
                if len(h) != length:
                    continue
                current = lineages(h, n)[-1]
                for a, b in combinations(current, 2):
                    p[index[h + (a | b,)]] += p[i] / comb(len(current), 2)
                p[i] = 0
        assert abs(sum(p) - 1) < 1e-12
        for g in rs:
            assert (
                abs(p[index[g]] - float(evaluate(polynomial(species, g, n), WITNESS)))
                < 1e-12
            )
        assert p[index[other]] > p[index[species]]
    print("Independent full-history Markov chain agrees on the probability tables.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--full-ctmc", action="store_true")
    args = parser.parse_args()
    check_exact()
    if args.full_ctmc:
        check_full_ctmc()
