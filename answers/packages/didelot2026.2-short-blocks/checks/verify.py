"""Independent path probabilities and exact short-block moment tests."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
import json
import random
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from three_state import block_matrix, law, likelihood, moments, rank, recover_star, star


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
        old_pi = (start[0], 1-start[0])
        old_p = ((1-a, a), (b, 1-b))
        assert law(start, matrix, (means[0], means[1], means[1]), 6) == law(
            old_pi, old_p, means[:2], 6,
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
    print(json.dumps(stats, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
