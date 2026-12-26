"""Replay the closed tripod formula with exact likelihood comparisons."""

from fractions import Fraction as F
from itertools import product
from math import prod

from tripod import PAIRS, folded_moments, law, maximum_likelihood


def compositions(total):
    for a in range(total + 1):
        for b in range(total - a + 1):
            for c in range(total - a - b + 1):
                yield a, b, c, total - a - b - c


def check():
    grid = [F(0), F(1, 4), F(1, 2), F(3, 4), F(1)]
    candidates = [law((a*b, a*c, b*c)) for a,b,c in product(grid, repeat=3)]
    comparisons = exact_cases = finite = 0
    for n in range(1, 11):
        for counts in compositions(n):
            fit = maximum_likelihood(counts)
            optimum = law(fit.pair_moments)
            assert sum(optimum) == 1 and all(p >= 0 for p in optimum)
            score = prod(p**c for p,c in zip(optimum, counts))
            assert score > 0
            if fit.finite_fidelities_squared is not None:
                square = fit.finite_fidelities_squared
                assert all(0 < r <= 1 for r in square)
                assert all(q*q == square[i]*square[j]
                           for q,(i,j) in zip(fit.pair_moments,PAIRS))
                finite += 1
            else:
                assert sum(p > 0 for p in fit.pair_moments) <= 1
            for candidate in candidates:
                candidate_score = prod(p**c for p,c in zip(candidate, counts))
                assert candidate_score <= score
                if candidate_score == score:
                    assert candidate == optimum
                comparisons += 1
            exact_cases += 1
    assert maximum_likelihood((17,27,32,24)).finite_fidelities_squared is None
    print(f"{exact_cases} exact fits ({finite} finite) and {comparisons} grid comparisons.")


if __name__ == "__main__":
    check()
