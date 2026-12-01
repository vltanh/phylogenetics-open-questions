"""Exact finite-sample moments of gene-tree diameter for a Markov branching model."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement
from math import comb, factorial, prod


@cache
def catalan(k):
    return comb(2*k, k) // (k+1)


def split_law(model):
    """Probability that the ordered left child has i of the m leaves."""
    if model == "Yule":
        return lambda m, i: Fraction(1, m-1)
    if model == "PDA":
        return lambda m, i: Fraction(catalan(i-1)*catalan(m-i-1), catalan(m-1))
    raise ValueError(f"Unknown model: {model}")


def mixed_penalty(n, heights, split):
    """E[product of binom(k_h, 2) for h in heights], retaining repeated heights."""
    zero = (0,)*len(heights)
    top = (2,)*len(heights)

    @cache
    def children(m, t):
        result = defaultdict(Fraction)
        for i in range(1, m):
            weight = split(m, i)
            for a, x in bounded(i, t).items():
                for b, y in bounded(m-i, t).items():
                    index = tuple(p+q for p, q in zip(a, b))
                    if max(index) <= 2:
                        result[index] += weight*x*y
        return result

    @cache
    def bounded(m, t):
        if t < 0:
            return {}
        if m == 1:
            return {zero: Fraction(1)}
        if t == 0:
            return {}
        if t >= m:
            return bounded(m, m-1)
        below = bounded(m, t-1)
        exact = children(m, t-1).copy()
        for index, value in children(m, t-2).items():
            exact[index] -= value
        for j, h in enumerate(heights):
            if h == t:
                for index, value in tuple(exact.items()):
                    if index[j] < 2:
                        higher = index[:j] + (index[j]+1,) + index[j+1:]
                        exact[higher] += value
        for index, value in below.items():
            exact[index] += value
        return {index: value for index, value in exact.items() if value}

    value = bounded(n, n-1).get(top, Fraction(0))
    bounded.cache_clear()
    children.cache_clear()
    return value


def raw_moments(n, order, split):
    """Return E[D^j] for 0 <= j <= order, for a supplied ordered split law."""
    if n < 2 or order < 0:
        raise ValueError("Require at least two taxa and a nonnegative moment order")
    penalty = [Fraction(1)]
    # Two disjoint clades of height h each occupy at least h+1 leaves.
    for j in range(1, order+1):
        total = Fraction(0)
        for heights in combinations_with_replacement(range(1, n//2), j):
            multiplicity = factorial(j) // prod(factorial(v) for v in Counter(heights).values())
            total += multiplicity*mixed_penalty(n, heights, split)
        penalty.append(total)
    baseline = comb(n-1, 2)
    return [sum(comb(j, i)*baseline**(j-i)*(-1)**i*penalty[i] for i in range(j+1))
            for j in range(order+1)]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--taxa", type=int, default=10)
    parser.add_argument("--order", type=int, default=2)
    args = parser.parse_args()
    for name in ("PDA", "Yule"):
        values = raw_moments(args.taxa, args.order, split_law(name))
        for j, value in enumerate(values[1:], 1):
            print(f"{name} E[D^{j}] = {value}")
        if len(values) >= 3:
            print(f"{name} Var[D] = {values[2]-values[1]**2}")
