"""Synthetic exact endpoint checks and finite numerical objective comparisons."""

from fractions import Fraction as Q
from itertools import product
from math import exp, fsum, isclose, log, sqrt
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from penalties import (dot, entropy_centroid, fit_moment_mixture, gamma_raw_moments,
                       jc_pair, marginal_score, moment_objective, olsen_projection,
                       posterior_rows, relative_entropy)


def check_centers():
    rng = Random(2008)
    count = 0
    for _ in range(200):
        rows = []
        for _ in range(5):
            x = [rng.randrange(1, 21) for _ in range(4)]
            rows.append(tuple(Q(v, sum(x)) for v in x))
        a = [rng.randrange(1, 21) for _ in rows]
        weights = tuple(Q(v, sum(a)) for v in a)
        p = [rng.randrange(1, 21) for _ in range(4)]
        center = tuple(Q(v, sum(p)) for v in p)
        mean, pen = entropy_centroid(rows, weights)
        observed = dot(weights, (relative_entropy(row, center) for row in rows))
        assert isclose(observed, pen + relative_entropy(mean, center), abs_tol=1e-14)
        assert pen >= -1e-15
        count += 1
    mean, pen = entropy_centroid([(1, 0), (0, 1)], [.5, .5])
    assert mean == (.5, .5) and isclose(pen, log(2))
    _, pen = entropy_centroid([(.5, .5), (.5, .5)], [.5, .5])
    assert pen == 0
    profile = (Q(1, 6), Q(1, 3), Q(1, 2))
    row_sets = [tuple(tuple(s * v for v in profile) for s in (0, 1, 2, 5)),
                ((Q(0),)*3,)*4]
    for rows in row_sets:
        best, loss = olsen_projection(rows)
        assert loss == 0 and sum(best) == 1
    for _ in range(200):
        rows = tuple(tuple(Q(rng.randrange(8), 10) for _ in range(3)) for _ in range(5))
        best, loss = olsen_projection(rows)
        totals = tuple(map(sum, rows))
        assert sum(best) == 1
        for c in ((Q(1, 2), Q(1, 3), Q(1, 6)), (Q(0), Q(0), Q(1)), best):
            actual = sum(sum((u - s*v)**2 for u, v in zip(row, c))
                         for row, s in zip(rows, totals)) / len(rows)
            extra = sum(s*s for s in totals) * sum((a-b)**2 for a,b in zip(c,best)) / len(rows)
            assert actual == loss + extra
            count += 1
    return count


def check_moments():
    assert gamma_raw_moments(Q(1), 4) == (1, 2, 6, 24)
    assert gamma_raw_moments(Q(2), 4) == (1, Q(3, 2), 3, Q(15, 2))
    rates1, mass1 = (Q(1, 2), Q(3)), (Q(4, 5), Q(1, 5))
    rates2, mass2 = (Q(1, 3), Q(5, 2)), (Q(9, 13), Q(4, 13))
    for rates, mass in ((rates1, mass1), (rates2, mass2)):
        assert tuple(sum(w * r**j for w, r in zip(mass, rates)) for j in (1, 2)) == (1, 2)
    assert not isclose(dot((exp(-r) for r in rates1), mass1),
                       dot((exp(-r) for r in rates2), mass2))
    slow, fast = Q(1, 2), Q(1, 4)
    c = (jc_pair(slow, True), jc_pair(fast, True))
    d = (jc_pair(slow, False), jc_pair(fast, False))
    assert c[0] * c[1] < (sum(c) / 2) ** 2
    assert c[0] * d[1] > (sum(c) / 2) * (sum(d) / 2)
    assert c[0]*c[1] == Q(280, 16384) and c[0]*d[1] == Q(120, 16384)
    posterior = posterior_rows((c, d), (.5, .5))
    empirical_post = tuple(dot((.5, .5), col) for col in zip(*posterior))
    assert not isclose(empirical_post[0], .5)
    ll = marginal_score((c,d), (.5,.5), (.5,.5))
    for rows in (posterior, ((.5,.5),(.5,.5)), ((1,0),(0,1))):
        free_energy = fsum(.5 * (dot(row, (log(p) for p in lk)) - relative_entropy(row, (.5,.5)))
                                  for row, lk in zip(rows, (c,d)))
        distance = fsum(.5 * relative_entropy(row, true) for row, true in zip(rows, posterior))
        assert isclose(ll - free_energy, distance, abs_tol=1e-14)


def check_mixture():
    rates = (.25, .75, 1.5, 2.0)
    target = (.2, .44, .2, .16)
    likes = tuple(tuple(jc_pair(exp(-r), x) for r in rates) for x in (True, False))
    f = (.71, .29)
    A = tuple(tuple(r**j for r in rates) for j in (1,2,3))
    visited = 0
    scores = []
    helmert = tuple(tuple((int(k < j) - j*int(k == j)) / sqrt(j * (j + 1))
                          for k in range(4)) for j in range(1,4))
    for lam, stable in ((.05, False), (.1, True), (1., True), (20., True)):
        evaluate = moment_objective(likes, f, helmert if stable else A, target, lam)
        w, value, gap = fit_moment_mixture(likes, f, rates, target, lam, 3,
                                          tolerance=1e-6, max_iterations=2000, orthogonal=stable)
        assert min(w) >= 0 and isclose(sum(w), 1, abs_tol=1e-14)
        assert gap < 1e-5 and value + 1e-10 >= evaluate(target)[0]
        for x in product(range(9), repeat=4):
            if sum(x) != 8:
                continue
            score, _ = evaluate(tuple(t / 8 for t in x))
            assert score <= value + gap + 1e-14
            visited += 1
        scores.append(sqrt(sum((a-b)**2 for a,b in zip(w,target))))
    assert scores[1] > scores[2] > scores[3]
    return visited


def check_discretization():
    count = 0
    for bins, cutoff in product((4, 8, 24, 64), (2., 5., 8.)):
        h = cutoff / bins
        weights = []
        rates = []
        for j in range(bins):
            low, high = j*h, (j+1)*h
            mass = exp(-low) - exp(-high)
            weights.append(mass)
            rates.append(((low + 1) * exp(-low) - (high + 1) * exp(-high)) / mass)
        weights.append(exp(-cutoff))
        rates.append(cutoff + 1)
        assert isclose(sum(weights), 1, abs_tol=1e-14)
        assert isclose(dot(weights, rates), 1, abs_tol=1e-14)
        for length in (.035, .17, .8, 3.1):
            exact = jc_pair(1 / (1 + length), True)
            approximate = dot(weights, (jc_pair(exp(-r * length), True) for r in rates))
            assert 4 * abs(exact - approximate) <= h * length + exp(-cutoff)
            count += 1
    return count


if __name__ == "__main__":
    print(f"{check_centers()} entropy and exact rank-one projection identities")
    check_moments()
    print("Gamma moments, inequivalent hard assignments, and exact variational gap checks")
    print(f"{check_mixture()} comparisons with small simplex grids")
    print(f"{check_discretization()} exact-law two-leaf gamma bin comparisons")
