"""Exact short-word checks by dynamic programming and a Walsh transform."""

from fractions import Fraction as Q


def score(n, x):
    row = [0] * (n + 1)
    for i in range(n):
        previous, row = row, [0]
        for j in range(n):
            match = ((x >> i) ^ (x >> (n + j))) & 1 == 0
            row.append(max(previous[j] + match, previous[j + 1], row[-1]))
    return row[-1]


def check(n):
    size = 1 << (2*n)
    positions = range(2*n)
    values = [score(n, x) for x in range(size)]
    variance = Q(sum(v*v for v in values), size) - Q(sum(values), size)**2
    assert variance <= Q(n, 4)
    if n >= 2:
        assert variance <= Q(37*n, 160)
    coeff = values.copy()
    ties = []
    for i in positions:
        bit = 1 << i
        ties.append(Q(sum(v == values[x ^ bit] for x, v in enumerate(values)), size))
        for x in range(size):
            if x & bit:
                low, high = coeff[x ^ bit], coeff[x]
                coeff[x ^ bit], coeff[x] = low + high, high - low
                assert abs(values[x] - values[x ^ bit]) <= 1
            if i % n and (x >> (i-1)) & 3 in (1, 2):
                assert abs(values[x] - values[x ^ (bit | (bit >> 1))]) <= 1
    assert all(c == 0 for s, c in enumerate(coeff) if s.bit_count() % 2)
    assert sum(c*c for c in coeff[1:]) == variance * size**2
    gaps = []
    for i in positions:
        a = [Q(2 * coeff[(1 << i) | (1 << k)], size) if i != k else Q(0)
             for k in positions]
        gaps.append(1 - sum(c*c for c in a))
        assert gaps[-1] >= ties[i] >= 0
        if n >= 3:
            d = sum(ties[k] for k in positions if abs(k-i) <= 2 and k//n == i//n)
            assert 2 * max(map(abs, a)) <= 1 + d
            assert 3 <= 20*gaps[-1] + 4*d
    assert 16*variance + sum(ties) + sum(gaps) <= 4*n
    return variance


if __name__ == "__main__":
    results = [check(n) for n in range(8)]
    assert results[:3] == [0, Q(1, 4), Q(23, 64)]
    for n, var in enumerate(results):
        print(n, var)
