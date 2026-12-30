"""Independent Poisson mass and edge subdivision checks."""
from decimal import Decimal as D, localcontext
from functools import cache
from itertools import product
from math import factorial

from model import Model
from poisson import forward_poisson


def compare():
    q = D('0.4')
    p_left, p_first, p_second = D('0.6'), D('0.9'), D('0.8')
    base = D('0.7')
    mean_left = base * (1 - p_left)
    mean_right = base * (1 - p_first * p_second)
    star = Model((-1, 0, 0), (D(1), p_left, p_first * p_second),
                 (1, 0, 0), q, (D(1),), (D(1),), {'A': D(1)},
                 ({}, {('A', 'A'): D(1)}, {('A', 'A'): D(1)}))
    subdivided = Model((-1, 0, 0, 2), (D(1), p_left, p_first, p_second),
                       (1, 0, 0, 0), q, (D(1),), (D(1),), {'A': D(1)},
                       star.substitution + (star.substitution[-1],))

    def poisson(mean, k):
        return (-mean).exp() * mean**k / factorial(k) if k >= 0 else D(0)

    @cache
    def cycle(i, j):
        value = D(0)
        for a, b in product((0, 1), repeat=2):
            probability = (p_left if a else 1 - p_left) * (
                p_first * p_second if b else 1 - p_first * p_second
            )
            value += probability * poisson(mean_left, i-a) * poisson(mean_right, j-b)
        return value

    @cache
    def likelihood(i, j):
        value = int(i == j == 0) * (1 - q)
        value += q * sum(
            cycle(a, b) * likelihood(i-a, j-b)
            for a, b in product(range(i+1), range(j+1)) if a or b
        )
        return value / (1 - q * cycle(0, 0))

    for i, j in product(range(4), repeat=2):
        words = ('A'*i, 'A'*j)
        value = forward_poisson(star, words, (D(0), mean_left, mean_right))
        longer = forward_poisson(
            subdivided, words, (D(0), mean_left, base*(1-p_first), base*(1-p_second))
        )
        assert abs(value - likelihood(i, j)) < D('1e-58')
        assert abs(value - longer) < D('1e-58')
    print("Verified 16 analytic Poisson likelihoods and 16 edge-subdivision comparisons.")


if __name__ == '__main__':
    with localcontext() as ctx:
        ctx.prec = 65
        compare()
