"""Independent exact occupancy, path and likelihood-ratio checks."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, prod, sqrt, isclose
from genealogy import (
    affinity,
    floor_attained,
    wf_error,
    wf_error_float,
    wf_stages,
    tv_bounds,
)


def occupancy():
    for N in range(2, 7):
        for b, (a, q, p) in zip(range(2, N + 1), wf_stages(N, N)):
            kinds = Counter(
                len(set(history)) for history in product(range(N), repeat=b)
            )
            assert a == F(kinds[b - 1], N**b) and q == 1 - F(kinds[b], N**b)
    for N in range(2, 51):
        for a, q, p in wf_stages(N, N):
            assert a <= p <= q
        assert floor_attained(wf_stages(N, N))
    print("Verified exact parent occupancy and Wright–Fisher stage inequalities.")


def paths():
    for N, n in [(5, 3), (6, 4), (7, 5)]:
        stages = tuple(wf_stages(N, n))
        R = prod(a / q for a, q, p in stages)
        common = F(0)
        for waits in product(range(5), repeat=n - 1):
            px = prod(a * (1 - q) ** w for (a, q, p), w in zip(stages, waits))
            qx = prod(p * (1 - p) ** w for (a, q, p), w in zip(stages, waits))
            assert px <= qx
            common += min(px, qx)
        tail = R - prod((a / q) * (1 - (1 - q) ** 5) for a, q, p in stages)
        assert 1 - common - tail == wf_error(N, n)
        lo, hi = tv_bounds(stages, (5,) * (n - 1))
        assert lo == wf_error(N, n) <= hi
    tests = [
        ((F(1, 3), F(2, 3), F(1, 2)), (F(1, 4), F(1, 2), F(1, 3))),
        ((F(3, 5), F(2, 3), F(1, 3)), (F(1, 2), F(2, 3), F(1, 3))),
        ((F(1, 10), F(1, 3), F(1, 2)), (F(1, 4), F(1, 2), F(1, 3))),
    ]
    zero_binary = ((F(0), F(1, 3), F(1, 2)),)
    assert floor_attained(zero_binary) and tv_bounds(zero_binary, (3,)) == (1, 1)
    assert affinity(zero_binary) == 0
    for i, stages in enumerate(tests):
        assert floor_attained(stages) == (i == 0)
        upper = 1.0
        for a, q, p in stages:
            finite = sum(
                sqrt(float(a * p * ((1 - q) * (1 - p)) ** w)) for w in range(140)
            )
            upper *= finite
        assert isclose(upper, affinity(stages), rel_tol=1e-12)
    print("Verified path overlap, tail intervals, the zero-binary case and Hellinger affinity.")


if __name__ == "__main__":
    occupancy()
    paths()
    for N, n in [(10, 4), (100, 10), (10**6, 100), (10**9, 1000)]:
        x = wf_error_float(N, n)
        if N <= 100:
            assert isclose(x, float(wf_error(N, n)), abs_tol=1e-13)
        print("N", N, "n", n, "full timed total variation", format(x, ".10f"))
