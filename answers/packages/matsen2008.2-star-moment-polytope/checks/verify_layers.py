"""Exact checks for the parity construction and the automatic facets."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, lcm

from full_star import Star, coefficients, dot, transform


def masks(bits, size):
    return [sum(t) for t in combinations(bits, size)]


def accumulate(row, n):
    """Sum over every subset by toggling each bit in turn."""
    out = list(row)
    for i in range(n):
        bit = 1 << i
        for x in range(1 << n):
            if x & bit:
                out[x] += out[x ^ bit]
    return out


def check_family(n, s, deletions, assignment):
    """Build the monomial expansion, then test its values at all endpoints."""
    assert s % 2 == 0 and 0 <= deletions < s <= n
    weights = [0] * (1 << n)
    free = [1 << i for i in range(s, n)]
    core = (1 << s) - 1
    multiplier = 1
    for i in range(deletions + 1):
        k = 3 * i
        b = comb(k + 2, k)
        for j, factor in [(k, 1), (k + 2, -b), (k + 4, b * comb(k + 4, k + 2))]:
            for t in masks(free, j):
                weights[core | t] += multiplier * factor
        multiplier *= 2 * comb(k + 3, k)
        if i < deletions:
            core ^= 1 << i
    assert set(assignment) == set(masks(free, 3 * (deletions + 1)))
    for t, j in assignment.items():
        assert deletions <= j < s
        weights[(core ^ (1 << j)) | t] += multiplier
    assert all(not v or x.bit_count() % 2 == 0 for x, v in enumerate(weights))
    p = accumulate(weights, n)
    core = (1 << s) - 1
    assert p[0] == 0 and min(p) >= 0 and p[core] == 1
    signed = [w if x.bit_count() % 2 == 0 else -w for x, w in enumerate(p)]
    balances = accumulate(signed, n)
    assert all(not balances[x] for x in range(1 << n) if x.bit_count() % 2)
    for i in range(deletions + 1):
        k = 3 * (i + 1)
        for t in masks(free, k):
            j = i if i < deletions else assignment[t]
            b = core | t
            chosen = b ^ (1 << j)
            assert p[b] == 0
            assert [b ^ (1 << u) for u in range(n)
                    if b >> u & 1 and p[b ^ (1 << u)]] == [chosen]
            prior = [p[core | x] for x in masks([y for y in free if y & t], k - 3)]
            assert min(prior) > 0 and p[chosen] == 2 * sum(prior)
        core ^= 1 << i
    return p


def automatic(n):
    """Fix one sign to take patterns modulo global reversal."""
    model = Star(n)
    family = set(model.rows)
    seen = set()
    for z in range(2, 1 << n, 2):
        row = tuple((1 << max(0, x.bit_count() - 1)) if x & z in (0, x) else 0
                    for x in range(1 << n))
        assert row in family
        seen.add(row)
    assert len(seen) == 2**(n - 1) - 1
    retained = model.positive_facets()
    assert retained == sorted(map(coefficients, family - seen))
    assert len(retained) + len(seen) == len(model.rows)
    tests = model.positive_tests()
    assert len(set(tests)) == len(tests) == len(family) + 2
    # Perturb the uniform law by an odd character in either direction.
    # Each extra test rejects one of these laws on its own.
    rejected = set()
    for a in range(1 << n):
        if a.bit_count() % 2 == 0:
            continue
        for sign in [-1, 1]:
            table = [2 + sign * (-1)**((a & z).bit_count()) for z in range(1 << n)]
            q = transform(table)
            assert min(table) > 0 and sum(table) == 2 << n
            bad, = [c for c in tests if dot(c, q) < 0]
            rejected.add(bad)
    assert rejected == set(tests) - set(retained)
    # Equal totals and opposite slacks make each pairwise midpoint feasible.
    base = (1 << n) * ((1 << n) + 1) + 2 * max(map(sum, family))
    mass = base * lcm(*(r.count(0) for r in family))
    for row in family:
        k = mass // row.count(0)
        weights = [(-1 if w else k - 1) for w in row]
        assert sum(weights) == mass - (1 << n)
        assert dot(row, weights) == -sum(row)
        assert all(dot(r, weights) >= sum(r) for r in family if r != row)
        if row in seen:
            continue
        for z in range(0, 1 << n, 2):
            assert any(not w and x & z in (0, x) for x, w in enumerate(row))
        # Integer versions of the strictly positive separating witnesses.
        table = [sum(w << max(s.bit_count() - 1, 0)
                     for s, w in enumerate(weights) if s & z in (0, s))
                 for z in range(1 << n)]
        q = transform(table)
        assert min(table) > 0 and q[0] == (1 << n) * sum(weights)
        assert [c for c in tests if dot(c, q) < 0] == [coefficients(row)]


def scalar_profile(length):
    """Determine the nonzero entry in each successive pair by odd balance."""
    assert length % 2 == 0
    seq = [Fraction(1), Fraction(1)]
    for t in range(3, length, 2):
        residual = sum((-1)**i * comb(t, i) * x for i, x in enumerate(seq))
        if t % 4 == 3:
            assert residual < 0
            seq.extend([-residual / t, Fraction(0)])
        else:
            assert residual > 0
            seq.extend([Fraction(0), residual])
    for t in range(1, length, 2):
        assert sum((-1)**i * comb(t, i) * seq[i] for i in range(t + 1)) == 0
    return seq


def marked_profile(n, size, h, assignment, seq):
    """Evaluate the marked row directly and check all its odd equations."""
    assert h % 4 == 3 and size % 2 == 0 and size > 0
    core = (1 << size) - 1
    free = [1 << i for i in range(size, n)]
    assert set(assignment) == set(masks(free, h))
    assert all(0 <= i < size for i in assignment.values())
    k = h - 1
    scale = lcm(*(r.denominator for r in seq[:n + 1]))
    u = [int(r * scale) for r in seq[:n + 1]]
    marks = [0] * (1 << n)
    for t, i in assignment.items():
        marks[(core ^ (1 << i)) | t] = h * u[k]
    p = accumulate(marks, n)
    for x in range(1 << n):
        if x & core == core:
            t = x.bit_count() - size
            p[x] += u[t] + u[k] * (comb(k + 2, k) * comb(t, k + 2) - comb(t, k))
            if t in (k, h):
                assert p[x] == 0
    assert p[0] == 0 and p[core] == scale and min(p) >= 0
    signed = [w * (-1)**x.bit_count() for x, w in enumerate(p)]
    balances = accumulate(signed, n)
    assert all(not balances[x] for x in range(1 << n) if x.bit_count() % 2)
    for t, i in assignment.items():
        b = core | t
        assert [j for j in range(size) if p[b ^ (1 << j)]] == [i]
        assert p[b ^ (1 << i)] == h * u[k]
    return p


def check_marked():
    seq = scalar_profile(128)
    for n, size, h in [(5, 2, 3), (10, 2, 7), (13, 4, 7), (14, 2, 11)]:
        free = [1 << i for i in range(size, n)]
        for shift in range(size):
            a = {t: (shift + i) % size for i, t in enumerate(masks(free, h))}
            p = marked_profile(n, size, h, a, seq)
            if n == 5:
                assert any(r[3] and all(not w or v for w, v in zip(r, p, strict=True))
                           for r in Star(5).rows)
    for n in range(8, 257):
        d = n // 8
        exponent = comb(8*d - 2, 4*d - 1)
        assert exponent <= comb(n - 2, 4*d - 1)
        assert (8*d - 1) * exponent >= 2**(8*d - 2)
        assert (n - 1) * exponent * 512 >= 2**n


def run():
    check_marked()
    for n in range(3, 6):
        automatic(n)
    family = Star(5).rows
    for j in [0, 1]:
        p = check_family(5, 2, 0, {28: j})
        witnesses = [r for r in family if r[3] and all(
            not v or w for v, w in zip(r, p, strict=True))]
        assert witnesses and all(r[0] == 0 and r[31 ^ (1 << j)] for r in witnesses)
    for choices in product(range(2), repeat=4):
        check_family(6, 2, 0, dict(zip(masks([4, 8, 16, 32], 3), choices, strict=True)))
    for s, depth, n in [(4, 1, 11), (4, 2, 14), (6, 1, 13)]:
        ts = masks([1 << j for j in range(s, n)], 3 * (depth + 1))
        for shift in range(s - depth):
            check_family(n, s, depth, {t: depth + (j + shift) % (s - depth)
                                    for j, t in enumerate(ts)})
    for d in range(1, 33):
        s = 2 * ((d + 2) // 2)
        assert s - (d - 1) >= 2 and 7 * d + 2 - s >= 6 * d
        assert comb(6 * d, 3 * d) * (6 * d + 1) >= 2**(6 * d)
    print("Subset layers, forced choices and positive-input tests passed.")


if __name__ == "__main__":
    run()
