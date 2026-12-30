"""Synthetic exact arithmetic checks. Run with Python 3.10 or later."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import lcm, prod
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from gap import gap_counts, reference_rows, triple_distribution, triple_exact_p, triple_mc_p, triple_mean
from gap import marginal_tail, posterior_mean_p
from msc import bank_tail, evaluate, plus, prescribed_mergers, tail_upper_bound, topology_polynomials


def direct(banks, allowed):
    histogram = Counter()
    for draw in product(*banks):
        totals = [sum(column) for column in zip(*draw)]
        histogram[min(totals[j] for j in allowed) - min(totals)] += 1
    return histogram


def check_convolution():
    rng = Random(28)
    checks = 0
    for loci in range(1, 6):
        for width in range(1, 6):
            for _ in range(10):
                banks = [[tuple(rng.randrange(7) for _ in range(width))
                          for _ in range(rng.randrange(1, 5))] for _ in range(loci)]
                allowed = rng.sample(range(width), rng.randrange(1, width + 1))
                assert gap_counts(banks, allowed) == direct(banks, allowed)
                checks += 1
    for rows in product(((5, 1, 1), (2, 3, 0), (1, 2, 3)), repeat=4):
        banks = [[tuple(int(i != j) for j in range(3))
                  for i, amount in enumerate(row) for _ in range(amount)] for row in rows]
        assert triple_distribution(rows) == direct(banks, [0])
        checks += 1
    return checks


def check_conditional_level():
    rows = ((0, 1, 3), (1, 1, 5), (0, 0, 4))
    reference = reference_rows(rows)
    score = {draw: triple_mean(draw) for draw in product(*reference)}
    cutoffs = {triple_exact_p(draw) for draw in score}
    checks = 0
    for x in product((Q(0), Q(1, 5), Q(1, 2), Q(1)), repeat=len(rows)):
        weights = {}
        for draw in score:
            numerator = prod(xi * (3 + sum(row)) / 3 + (1 - xi) * (1 + row[0])
                             for xi, row in zip(x, draw))
            denominator = prod(sum(1 + row[0] for row in orbit) for orbit in reference)
            weights[draw] = numerator / denominator
        assert sum(weights.values()) == 1
        for alpha in cutoffs:
            actual = sum(p for draw, p in weights.items()
                         if Q(sum(t >= score[draw] for t in score.values()), len(score)) <= alpha)
            assert actual <= alpha
            checks += 1
    assert triple_exact_p(((0, 1, 0),)) == Q(2, 3)
    assert triple_mc_p(rows, 50, Random(43)) == triple_mc_p(rows, 50, Random(43))
    anti_orbit = reference_rows(((0, 0, 1),) * 3)
    anti_draws = [draw for draw in product(*anti_orbit) if all(row[0] == 0 for row in draw)]
    exact_size = Q(sum(triple_exact_p(draw) <= Q(2, 27) for draw in anti_draws), len(anti_draws))
    assert exact_size == Q(1, 4) > Q(2, 27)
    return checks


def check_msc():
    null_tree = ((0, 1), 2)
    alt_tree = ((0, 2), 1)
    other_tree = (0, (1, 2))
    laws = topology_polynomials(null_tree)
    assert laws == {null_tree: {(0,): Q(1), (1,): Q(-2, 3)},
                    alt_tree: {(1,): Q(1, 3)}, other_tree: {(1,): Q(1, 3)}}
    assert prescribed_mergers(3, 1, 0, 1) == {(0,): Q(1, 3), (1,): Q(-1, 2), (3,): Q(1, 6)}
    checks = 0
    for tree in (((0, 1), (2, 3)), (((0, 1), 2), 3), ((((0, 1), 2), 3), 4)):
        laws = topology_polynomials(tree)
        leaves = 5 if tree[-1] == 4 else 4
        dimension = leaves - 2
        assert len(laws) == (105 if leaves == 5 else 15)
        total = {}
        for polynomial in laws.values():
            plus(total, polynomial)
        assert total == {(0,) * dimension: Q(1)}
        for point in product((Q(0), Q(1, 2), Q(1)), repeat=dimension):
            probs = [evaluate(polynomial, point) for polynomial in laws.values()]
            assert all(x >= 0 for x in probs) and sum(probs) == 1
            checks += 1

    laws = topology_polynomials(null_tree)
    channel = {gene: {tuple(int(i == j) for j in range(3)): Q(1)}
               for i, gene in enumerate((null_tree, alt_tree, other_tree))}
    tail = bank_tail(laws, 1, [channel] * 3, triple_mean, Q(3))
    assert tail == {(3,): Q(2, 27)}
    upper = tail_upper_bound(tail, 1, 10)
    assert upper == Q(2, 27) + Q(1, 90)
    return checks



def check_draws():
    # The first report pools all mass at three with half the mass at one.
    assert marginal_tail({0: 1, 1: 2, 3: 1}, 2) == Q(1, 2)
    assert marginal_tail({0: 1, 1: 2, 3: 1}, 1) == 1
    assert marginal_tail({0: 1, 1: 2, 3: 1}, 4) == 0
    assert posterior_mean_p([(0, 1, 0)]*4, balanced=True) == Q(2, 81)
    assert posterior_mean_p([(0, 1, 0)]*4) == Q(16, 81)
    for rows in ([(1, 0, 2), (3, 0, 1), (2, 2, 2)], [(2, 0, 0)], [(0, 3, 0)]*4):
        assert posterior_mean_p(rows, balanced=True) <= posterior_mean_p(rows)
    # An asymmetric finite data likelihood with a uniform analysis prior.
    A = ((Q(3, 4), Q(1, 4)), (Q(1, 2), Q(1, 2)), (Q(1, 5), Q(4, 5)))
    P = [tuple(a[d] / sum(z[d] for z in A) for a in A) for d in (0, 1)]
    K = [[sum(a[d] * P[d][j] for d in (0, 1)) for j in range(3)] for a in A]
    assert all(sum(row) == 1 for row in K)
    assert all(sum(column) == 1 for column in zip(*K))
    assert all(K[j][j] >= Q(1, 3) for j in range(3))
    prior = Q(2, 3), Q(1, 6), Q(1, 6)
    data = [sum(p*a[d] for p, a in zip(prior, A)) for d in (0, 1)]
    rows = [tuple(int(v * lcm(*(x.denominator for x in row))) for v in row) for row in P]
    assert all(tuple(Q(n, sum(row)) for n in row) == prob for row, prob in zip(rows, P))
    outcomes = [(posterior_mean_p([rows[i] for i in draw]), prod(data[i] for i in draw))
                for draw in product(range(2), repeat=3)]
    assert sum(p for _, p in outcomes) == 1
    for cutoff, _ in outcomes:
        assert sum(p for value, p in outcomes if value <= cutoff) <= cutoff
    for invalid in ([(0, 0, 0)], [], [(1, 2, 0.5)], [(-1, 2, 3)]):
        try:
            posterior_mean_p(invalid)
        except ValueError:
            continue
        raise AssertionError(invalid)


if __name__ == "__main__":
    check_convolution()
    check_conditional_level()
    check_msc()
    check_draws()
    print("PASS paired histograms, orbit calibration, MSC polynomials and posterior bounds")
