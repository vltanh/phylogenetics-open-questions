"""Check a finite-time critical process and homology-tag support independently."""

from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify as reference


def exp_interval(x, order):
    partial = sum(x ** n / factorial(n) for n in range(order + 1))
    next_term = x ** (order + 1) / factorial(order + 1)
    ratio_bound = x / (order + 2)
    assert 0 <= ratio_bound < 1
    return partial, partial + next_term / (1 - ratio_bound)


def critical_immigration(time, cap, proposals):
    """Killed Poisson proposal coefficients for the length process with birth and death one."""
    rate = 2 * cap + 1
    q = rate * time
    weights = [Q(1)] + [Q(0)] * cap
    totals = [Q(0)] * (cap + 1)
    for n in range(proposals + 1):
        for size, weight in enumerate(weights):
            totals[size] += q ** n / factorial(n) * weight
        following = [Q(0)] * (cap + 1)
        for size, weight in enumerate(weights):
            following[size] += weight * (1 - Q(2 * size + 1, rate))
            if size:
                following[size - 1] += weight * Q(size, rate)
            if size < cap:
                following[size + 1] += weight * Q(size + 1, rate)
        weights = following
    ex_lower, ex_upper = exp_interval(q, 5 * proposals)
    poisson_upper = 1 - sum(q ** n / factorial(n) for n in range(proposals + 1)) / ex_upper
    yule_upper = exp_interval(time, 5 * proposals)[1]
    cap_upper = yule_upper / (cap + 2)
    return [(v / ex_upper, v / ex_lower) for v in totals], poisson_upper, cap_upper


def check_finite_time():
    time, cap, proposals = Q(1, 2), 16, 65
    intervals, poisson_upper, cap_upper = critical_immigration(time, cap, proposals)
    # The critical birth–death process with immigration has a geometric length law.
    # The pure-birth coupling started at the immortal link gives a sharper cap bound.
    sharper_tail = (1 - 1 / exp_interval(time, 5 * proposals)[1]) ** (cap + 1)
    assert 0 < sharper_tail < cap_upper
    for size, (low, upper) in enumerate(intervals):
        exact = time ** size / (1 + time) ** (size + 1)
        assert low <= exact <= upper + poisson_upper + sharper_tail
    assert sharper_tail + poisson_upper < Q(1, 100000)
    for size in range(4):
        target = ((0, None),) * size
        coefficients = reference.ode_taylor(target, (), ((0,),), (1,), 1, (1,), 8)
        expected = [
            Q(0) if k < size else Q((-1) ** (k - size) * factorial(k),
                                    factorial(size) * factorial(k - size))
            for k in range(9)
        ]
        assert coefficients == expected


def check_tag_support():
    rates = (((-1, 1), (2, -2)), (Q(1, 2), Q(4, 3)), Q(3, 2), (Q(1), Q(0)))
    initial = (0, 1)
    for target in (
        ((0, 0), (0, 0)), ((1, 1), (0, 0)), ((0, 3),),
        ((0, 0), (0, None), (1, 0)),
    ):
        assert reference.ode_taylor(target, initial, *rates, 7) == [0] * 8
    # A newborn untagged type can mutate into a letter outside the insertion support.
    newborn = reference.ode_taylor(((1, None),), (), *rates, 3)
    assert newborn[:2] == [0, 0] and newborn[2] > 0


if __name__ == "__main__":
    check_finite_time()
    check_tag_support()
    print("Critical finite-time uniformization, geometric coefficients, and tag support passed")
