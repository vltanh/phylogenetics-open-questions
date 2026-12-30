"""Independent product enumeration, testing risks and matched central histograms."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import factorial, floor, isqrt, prod

from certify import PAIRS
from verify import witness


def histograms(m, k):
    if k == 1:
        yield (m,)
    else:
        for n in range(m + 1):
            for tail in histograms(m - n, k - 1):
                yield (n, *tail)


def mass(p, h):
    return factorial(sum(h)) * prod(x**n / factorial(n) for x, n in zip(p, h, strict=True))


def moments(h, values):
    return sum(h), sum(a * b for a, b in zip(h, values, strict=True))


def box_test():
    p, q = (Q(1, 4), Q(1, 2), Q(1, 4)), (Q(3, 8), Q(1, 4), Q(3, 8))
    f = (0, 1, 2)
    assert moments(p, f) == moments(q, f)
    for m in range(7):
        explicit = defaultdict(Q)
        for x in product(range(len(p)), repeat=m):
            h = tuple(x.count(i) for i in range(len(p)))
            explicit[h] += prod(p[i] for i in x)
        assert explicit == {h: mass(p, h) for h in histograms(m, len(p))}
        assert sum(explicit.values()) == 1
    # Rounding defects here repeat after eight observations.
    reps = {}
    for m in range(8, 101):
        z = tuple(floor(m * (v - u)) for u, v in zip(p, q, strict=True))
        key = moments(z, f)
        rep = reps.setdefault(key, z)
        d = tuple(i - j for i, j in zip(z, rep, strict=True))
        assert moments(d, f) == (0, 0)
        assert all(abs(di - m * (v - u)) <= 4 for di, u, v in zip(d, p, q, strict=True))
    for m in (144, 173, 225):
        k = isqrt(m - 1) + 1
        left, right = set(), set()
        common = Q(0)
        z = tuple(floor(m * (v - u)) for u, v in zip(p, q, strict=True))
        d = tuple(i - j for i, j in zip(z, reps[moments(z, f)], strict=True))
        for a, b in product(range(k), repeat=2):
            h1, h2 = floor(m * p[1]) + a, floor(m * p[2]) + b
            h = (m - h1 - h2, h1, h2)
            g = tuple(u + v for u, v in zip(h, d, strict=True))
            assert min(h) > 0 and min(g) > 0
            assert moments(h, f) == moments(g, f)
            for x, counts in [(p, h), (q, g)]:
                for nn, prob in zip(counts, x, strict=True):
                    assert (nn - m * prob) ** 2 <= 16 * m
            left.add(h)
            right.add(g)
            common += min(mass(p, h), mass(q, g))
        assert len(left) == len(right) == k**2 >= m

        def aggregate(dist, m=m):
            agg = defaultdict(Q)
            for h in histograms(m, len(dist)):
                agg[moments(h, f)] += mass(dist, h)
            return agg

        lp, lq = aggregate(p), aggregate(q)
        assert 0 < common <= sum(min(lp[z], lq[z]) for z in lp) < 1


def binary_test():
    p, q = witness((Q(1, 2),) * 4, Q(1, 2), Q(1, 1000))

    def mismatch(x):
        return tuple(int(x[i] != x[j]) for i, j in PAIRS)

    def means(dist):
        return tuple(sum(dist[x] * mismatch(x)[i] for x in dist) for i in range(len(PAIRS)))

    assert means(p) == means(q)

    # The aggregate laws can differ despite equal first moments.
    def distribution(dist):
        bins = defaultdict(Q)
        for x, y in product(dist, repeat=2):
            z = tuple(a + b for a, b in zip(mismatch(x), mismatch(y), strict=True))
            bins[z] += dist[x] * dist[y]
        assert sum(bins.values()) == 1
        return bins

    dp, dq = distribution(p), distribution(q)
    assert dp.keys() == dq.keys()
    optimal = sum(min(dp[z], dq[z]) for z in dp)
    assert 0 < optimal < 1
    decision = {z: int(dp[z] < dq[z]) for z in dp}
    assert optimal == sum(dp[z] * decision[z] + dq[z] * (1 - decision[z]) for z in dp)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    binary_test()
    box_test()
    print(
        "PASS histogram fibers, central grid matching, exact count laws and minimum testing error"
    )
