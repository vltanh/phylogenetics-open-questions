"""Check switch classes, state likelihoods, and finite linked-block gaps."""
from fractions import Fraction
from itertools import permutations, product
from random import Random

from quartet import (BASE, TRUE, FALSE, TIPS, ONE, add_transfer, cfn_flips,
                     class_mass, class_parsimony, displayed_split, equal_input,
                     linked_gap, mix, parsimony, path_fidelity, switch)


def score_checks():
    for donor, recipient in permutations(TIPS, 2):
        network = add_transfer(donor, recipient)
        displays = [switch(network, flag) for flag in (False, True)]
        signatures = {displayed_split(tree) for tree in displays}
        assert BASE in signatures and 1 <= len(signatures) <= 2
        for k in (2, 4):
            for obs in product(range(k), repeat=4):
                expected = min(parsimony(tree, obs, k) for tree in displays)
                assert expected == class_parsimony(signatures, obs)
    print("6,528 literal Fitch/Sankoff site checks on all twelve directed transfers")


def verify_network():
    true_network = add_transfer("C", "A")
    false_network = add_transfer("D", "A")
    truths = [switch(true_network, use_transfer) for use_transfer in (False, True)]
    rivals = [switch(false_network, use_transfer) for use_transfer in (False, True)]
    assert [displayed_split(t) for t in truths] == [BASE, TRUE]
    assert [displayed_split(t) for t in rivals] == [BASE, FALSE]
    beta = min(path_fidelity(tree, "B", "C") for tree in truths)
    for k in (2, 4):
        laws = [equal_input(t, k) for t in truths]
        if k == 2:
            assert laws == [cfn_flips(t) for t in truths]
        masses = [class_mass(law) for law in laws]
        true_mixture = mix(*laws, Fraction(1, 2))
        mixture_mass = class_mass(true_mixture)
        for p in [*masses, mixture_mass]:
            assert p[FALSE] > max(p[BASE], p[TRUE]) > 0
            assert p[FALSE] >= beta * Fraction(81, 100) * Fraction(k - 1, k * k)
            assert max(p[BASE], p[TRUE]) <= (1 - beta) * Fraction(k - 1, k)
            for length in range(1, 13):
                lower = length * (p[FALSE] - p[TRUE]) * (p[FALSE] + p[TRUE]) ** (length - 1)
                assert linked_gap(p, length) >= lower > 0
        gap = mixture_mass[FALSE] - mixture_mass[TRUE]
        print(f"{k} states: P(AB),P(AC),P(AD) = "
              f"{[float(mixture_mass[t]) for t in (BASE, TRUE, FALSE)]}, "
              f"gap={float(gap):.8f}, beta={beta}")


def random_binary():
    rng = Random(200703)
    for _ in range(160):
        short = Fraction(rng.randrange(1, 100), 100)
        a, d, h = [Fraction(rng.randrange(1, 100), 100) for _ in range(3)]
        net = add_transfer("C", "A", short, a, d, h)
        trees = [switch(net, flag) for flag in (False, True)]
        gamma = Fraction(rng.randrange(1, 20), 20)
        law = mix(*(equal_input(tree, 2) for tree in trees), gamma)
        m = {}
        for i, j in ((0, 3), (1, 2), (0, 2), (1, 3)):
            expected = sum(p * (1 if xs[i] == xs[j] else -1) for xs, p in law.items())
            predicted = sum(prob * path_fidelity(t, TIPS[i], TIPS[j])
                            for t, prob in zip(trees, (1 - gamma, gamma)))
            assert expected == predicted
            m[i, j] = expected
        p = class_mass(law)
        assert 4 * (p[FALSE] - p[TRUE]) == m[0, 3] + m[1, 2] - m[0, 2] - m[1, 3]
    print("160 exact random CFN mixture margins and all linked-block expectations through length 12")


if __name__ == "__main__":
    score_checks()
    verify_network()
    random_binary()
