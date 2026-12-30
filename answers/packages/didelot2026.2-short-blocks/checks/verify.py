"""Independent path probabilities and exact short-block moment tests."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import exp, expm1, isclose, log1p, prod
from pathlib import Path
import json
import random
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from three_state import (block_matrix, feasible_interval, law, likelihood, moments,
                         rank, recover_star, row_matrix, star, tagged)


def path_enumeration(initial, transition, means, word):
    if not word:
        return 1
    answer = 0
    for states in product(range(len(initial)), repeat=len(word)):
        probability = initial[states[0]]
        probability *= prod(transition[a][b] for a, b in zip(states, states[1:]))
        probability *= prod(means[s] if bit else (1-means[s]) for s, bit in zip(states, word))
        answer += probability
    return answer


def main():
    rng = random.Random(20261204)
    stats = Counter()
    observed_negative = False
    for _ in range(60):
        a, b = (F(rng.randint(1, 10), 13) for _ in range(2))
        if a+b == 1:
            continue
        observed_negative |= a+b > 1
        w = F(rng.randint(1, 12), 13)
        means = tuple(F(x, 21) for x in sorted(rng.sample(range(1, 16), 3)))
        start, matrix = star(a, b, w)
        four = law(start, matrix, means, 4)
        five = law(start, matrix, means, 5)
        assert rank(block_matrix(four)) == 3
        stats["four_site_rank_checks"] += 1
        assert recover_star(five) == ((a, b, w), means)
        assert recover_star(five, known_center=means[0]) == ((a, b, w), means)
        stats["five_site_parameter_recoveries"] += 2
        mean, (c1, c2, c3, c4), _ = moments(five)
        alpha, beta = 1-a-b, 1-b
        mass = 1-start[0]
        import_mean = w*means[1] + (1-w)*means[2]
        va = start[0]*mass*(means[0] - import_mean)**2
        vb = mass*w*(1-w)*(means[1]-means[2])**2
        assert (c1, c2, c3, c4) == tuple(va*alpha**k + vb*beta**k for k in range(1, 5))
        assert c1*c3-c2**2 == va*vb*alpha*beta*(alpha-beta)**2
        stats["exact_prony_covariance_checks"] += 1
        for word in rng.sample(list(five), 5):
            assert five[word] == path_enumeration(start, matrix, means, word)
            stats["enumerated_hidden_path_comparisons"] += 1
        block = (0,)*31 + (1,)*15 + (0,)*7 + (1,)*4
        assert likelihood(start, matrix, means, block) == likelihood(
            start, matrix, means, block, grouped=True,
        )
        stats["exact_run_grouping_checks"] += 1
        binary_pi = (start[0], 1-start[0])
        binary_p = ((1-a, a), (b, 1-b))
        assert law(start, matrix, (means[0], means[1], means[1]), 6) == law(
            binary_pi, binary_p, means[:2], 6,
        )
        stats["two_state_collapse_checks"] += 64
    assert observed_negative

    # A three-symbol law exactly shared by distinct nondegenerate two- and three-state models.
    pi, P = star(F(1, 8), F(3, 8), F(1, 2))
    mu = (F(1, 2), F(3, 8), F(5, 8))
    pi_small = (F(1, 2), F(1, 2))
    P_small = ((F(13, 16), F(3, 16)), (F(3, 16), F(13, 16)))
    mu_small = (F(7, 16), F(9, 16))
    assert law(pi, P, mu, 3) == law(pi_small, P_small, mu_small, 3)
    assert rank(block_matrix(law(pi, P, mu, 4))) == 3
    assert rank(block_matrix(law(pi_small, P_small, mu_small, 4))) == 2
    stats["short_law_sharpness_examples"] += 1

    # Full two-symbol block rank for a nonreversible three-state chain.
    transition = ((F(2, 3), F(1, 3), 0), (0, F(2, 3), F(1, 3)), (F(1, 3), 0, F(2, 3)))
    pi = (F(1, 3),)*3
    assert rank(block_matrix(law(pi, transition, (F(1, 5), F(2, 5), F(3, 5)), 4))) == 3
    stats["four_site_rank_checks"] += 1
    test_inverse(stats)
    test_length_bounds(stats)
    test_algebraic_witness(stats)
    test_origins(stats)
    test_endpoint(stats)
    if not __debug__:
        raise RuntimeError("Run without Python optimization.")
    path = Path(__file__).with_name("results.json")
    assert stats == json.loads(path.read_text()), stats
    print("PASS exact word tables, order, parameter recovery, calibration and endpoint checks")


def reject(*args):
    try:
        recover_star(*args)
    except ValueError:
        return
    raise AssertionError("Unexpectedly accepted an out-of-domain input.")


def test_inverse(stats):
    low, high = F(1, 5), F(2, 3)
    for a, b, w in product((F(1, 4), F(2, 3)), (F(1, 3), F(3, 4)), (F(1, 2), F(4, 5))):
        for c in (F(0), low, F(2, 5), w*low+(1-w)*high, high, F(1)):
            means = c, low, high
            params = (a, b, w), means
            row, matrix = star(*params[0])
            four = law(row, matrix, means, 4)
            five = law(row, matrix, means, 5)
            assert rank(block_matrix(four)) == (2 if a+b == 1 else 3)
            if a+b == 1:
                reject(five)
                stats["singular_rejections"] += 1
            else:
                assert recover_star(five) == params
                stats["unanchored_boundaries"] += 1
            if c not in (low, high):
                assert recover_star(four, c) == params
                stats["fixed_center_recoveries"] += 1
            else:
                reject(four, c)
            reject(four)
    changed = law(*star(F(1, 3), F(1, 4), F(1, 3)), (low, low, high), 5)
    head, tail = (0,)*5, (1,)*5
    changed[head], changed[tail] = changed[tail], changed[head]
    reject(changed)


def test_length_bounds(stats):
    tri = *star(F(1, 2), F(1, 3), F(1, 3)), (F(1, 8), F(3, 8), F(1, 2))
    two = ((F(3, 5), F(2, 5)), ((F(5, 7), F(2, 7)), (F(3, 7), F(4, 7))),
           (F(5, 24), F(1, 2)))
    left = *star(F(1, 2), F(2, 5), F(1, 2)), (F(1, 8), F(3, 8), F(5, 8))
    right = *star(F(1, 2), F(3, 10), F(7, 9)), (F(1, 8), F(23, 56), F(5, 8))
    for m, n in ((tri, two), (left, right)):
        assert law(*m, 3) == law(*n, 3)
        assert law(*m, 4) != law(*n, 4)
        stats["short_law_sharpness_examples"] += 1
    singular = *star(F(1, 2), F(1, 2), F(2, 5)), (F(1, 8), F(5, 16), F(5, 8))
    other = *star(F(1, 2), F(1, 2), F(25, 49)), (F(31, 160), F(9, 32), F(47, 80))
    small = ((F(3, 4), F(1, 4)), ((F(7, 8), F(1, 8)), (F(3, 8), F(5, 8))),
             (F(1, 4), F(1, 2)))
    assert law(*singular, 7) == law(*other, 7) == law(*small, 7)
    stats["singular_aliases"] += 1


def quadratic_law(a, b, p0, middle, shift, radicand, n):
    """Evaluate each probability in Q[x]/(x²-d) by rational interpolation.

    The weight is (1 + shift*x/d)/2. Each site contributes at most one
    power of x from each of the emission and transition, and the initial
    row has degree one. Interpolate at distinct integer nodes.
    """
    nodes = range(2*n+2)
    constant, coefficient = Counter(), Counter()
    for x in nodes:
        w = (1 + F(shift*x, radicand))/2
        means = F(p0, 170), F(middle-x, 170), F(middle+x, 170)
        table = law(*star(a, b, w), means, n)
        # Reduce the Lagrange basis polynomial modulo x²-d.
        c, d = F(1), F(0)
        for y in nodes:
            if y != x:
                c, d = (d*radicand-c*y)/(x-y), (c-d*y)/(x-y)
        for word, value in table.items():
            constant[word] += c*value
            coefficient[word] += d*value
    assert all(v == 0 for v in coefficient.values())
    assert sum(constant.values()) == 1 and min(constant.values()) > 0
    return dict(constant)


def test_algebraic_witness(stats):
    left = F(4, 9), F(1, 2), 9, 73, 13, 2464
    right = F(2, 9), F(4, 9), 15, 66, -3, 1953
    four = quadratic_law(*left, 4)
    assert four == quadratic_law(*right, 4)
    assert rank(block_matrix(four)) == 3
    x, y = (moments(quadratic_law(*m, 5)) for m in (left, right))
    assert x[0] == y[0] == F(33, 170)
    assert x[1][:3] == y[1][:3]
    assert x[1][3] == F(5468, 81*170**2)
    assert y[1][3] == F(5648, 81*170**2)
    stats["algebraic_length_checks"] += 1


def test_origins(stats):
    a, b, w = F(1, 4), F(1, 3), F(3, 5)
    means = F(1, 7), F(2, 7), F(4, 7)
    base = law(*star(a, b, w), means, 4)
    for q in (F(0), F(2, 5), F(1)):
        u, v = w+(1-q)*w*(1-w), w-q*w*(1-w)
        assert 0 < v < u < 1 and q*u+(1-q)*v == w
        pi, matrix, emissions = tagged(a, b, q, u, v, means)
        assert row_matrix(pi, matrix) == pi
        assert sum(pi) == 1 and all(sum(row) == 1 for row in matrix)
        assert law(pi, matrix, emissions, 4) == base
        stats["persistent_origin_checks"] += 1
    within, outside = (F(2, 3), F(4, 5)), (F(1, 5), F(1, 3))
    lo, hi = feasible_interval(w, within, outside)
    assert (lo, hi) == (F(4, 7), F(6, 7))
    for q in (lo, (lo+hi)/2, hi):
        l, u = within
        j, v = outside
        low = q*l+(1-q)*j
        high = q*u+(1-q)*v
        t = (w-low)/(high-low)
        x, y = l+t*(u-l), j+t*(v-j)
        assert 0 <= t <= 1 and q*x+(1-q)*y == w
        for L, H in ((1, 4), (1, 1), (3, 1)):
            posterior = q*(x*L+(1-x)*H)/(w*L+(1-w)*H)
            assert (posterior > q) == (L > H)
        stats["calibration_band_checks"] += 1


def test_endpoint(stats):
    def conditional(pi, matrix, p, bits):
        x = pi
        for y in bits:
            x = tuple(t * (r/3 if y else 1-r) for t, r in zip(row_matrix(x, matrix), p, strict=True))
        return sum(x)

    forks, pairs = [], []
    for a, b, w in ((F(1, 4), F(2, 3), F(1, 3)), (F(3, 4), F(2, 3), F(4, 5))):
        p = F(1, 7), F(2, 7), F(4, 7)
        pi, matrix = star(a, b, w)
        forks.append((pi, matrix, p))
        pairs.append(((pi[0], 1-pi[0]), ((1-a, a), (b, 1-b)), p[:2]))
        for bits, value in law(pi, matrix, p, 4).items():
            assert conditional(pi, matrix, p, bits) == value/3**sum(bits)
            stats["endpoint_checks"] += 1
        times = [-0.75*log1p(-4*x/3) for x in p]
        assert all(isclose(F(3, 4)*(1-exp(-4*t/3)), x)
                   for x, t in zip(p, times, strict=True))
        z, u = -log1p(-a), -log1p(-b)
        rate = z/times[0]
        extent = log1p(z/u)/z
        assert isclose(-expm1(-rate*times[0]), a)
        assert isclose(-expm1(-z/expm1(z*extent)), b)
        stats["real_parameter_checks"] += 1

    def marginal(panel, weight, bits, score):
        return weight*score(*panel[0], bits) + (1-weight)*score(*panel[1], bits)

    for bits in product((0, 1), repeat=5):
        def ratio(score):
            numerator = marginal(forks, F(1, 3), bits, score)
            denominator = marginal(pairs, F(2, 5), bits, score)
            assert denominator > 0
            return numerator / denominator
        assert ratio(conditional) == ratio(likelihood)
        stats["prior_ratio_checks"] += 1


if __name__ == "__main__":
    main()
