"""Cross-check elimination, direct sums, and the positive hardness witness."""

from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from evaluate import likelihood


def direct(initial, transition, contacts, emissions):
    prior = Q(0)
    evidence = Q(0)
    site_count = len(emissions)
    for states in product(range(len(initial)), repeat=site_count):
        weight = initial[states[0]]
        weight *= prod(transition[i][states[i]][states[i + 1]] for i in range(site_count - 1))
        weight *= prod(table[states[i]][states[j]] for i, j, table in contacts)
        prior += weight
        evidence += weight * prod(emissions[i][state] for i, state in enumerate(states))
    return evidence / prior


def verify_elimination():
    initial = [Q(2, 3), Q(1, 3)]
    transition = [[[Q(3, 4), Q(1, 4)], [Q(2, 5), Q(3, 5)]]] * 5
    emissions = [[Q(i, 10), Q(9 - i, 10)] for i in range(6)]
    contact = [list(map(Q, (2, 1))), list(map(Q, (1, 3)))]
    nested = [(0, 5, contact), (1, 4, contact), (2, 3, contact)]
    crossing = [(0, 3, contact), (1, 4, contact), (2, 5, contact)]
    checks = 0
    for contacts in [[], nested, crossing]:
        expected = direct(initial, transition, contacts, emissions)
        for order in permutations(range(6)):
            value, _ = likelihood(initial, transition, contacts, emissions, order)
            assert value == expected
            checks += 1
        value, width = likelihood(initial, transition, contacts, emissions)
        assert value == expected
        if contacts == nested:
            assert width <= 2
        if not contacts:
            assert width == 1
    return checks



def verify_boundaries():
    initial = [Q(0), Q(1)]
    transitions = [[[Q(1), Q(0)], [Q(0), Q(1)]]]
    emissions = [[Q(1), Q(0)], [Q(0), Q(1)]]
    assert likelihood(initial, transitions, [], emissions, iter((1, 0))) == (0, 1)
    assert likelihood([1], [], [], [[1]]) == (1, 0)

    try:
        likelihood([1], [], [], [[Q(3, 2)]])
    except ValueError as error:
        assert "Emission" in str(error)
    else:
        raise AssertionError("An emission likelihood above one was accepted.")


def distinct_tip_emission(u):
    """Prune two distinct tip residues directly in the uniform 20-state model."""
    left, right = 0, 1
    def kernel(parent, child):
        return (u if parent == child else 0) + (1 - u) / 20
    return sum(kernel(root, left) * kernel(root, right) / 20 for root in range(20))


def verify_hardness(n):
    pairs = tuple(combinations(range(n), 2))
    initial = [Q(1, 2)] * 2
    transition = [[initial, initial]] * (n - 1)
    penalty = Q(1, 2 ** (n + 3))
    q = Q(1, 2 ** (12 * n + 3))
    fast = distinct_tip_emission(Q(1, 2))
    slow = distinct_tip_emission(1 - q)
    assert fast == Q(3, 1600)
    assert slow == (2 * q - q * q) / 400 > 0
    assert slow < q

    table = [[1, 1], [1, penalty]]
    checks = 0
    for edges_present in product((False, True), repeat=len(pairs)):
        edges = [edge for edge, present in zip(pairs, edges_present) if present]
        value, _ = likelihood(initial, transition, [(i, j, table) for i, j in edges], [[fast, slow]] * n)
        independent_count = sum(
            all(not (state[i] and state[j]) for i, j in edges)
            for state in product((False, True), repeat=n)
        )
        encoded = fast ** n / value
        bit_bound = 24 * n ** 2 + 27 * n + (n + 3) * len(edges) + 1
        assert value.numerator <= 2 ** bit_bound and value.denominator <= 2 ** bit_bound
        assert abs(encoded - independent_count) <= Q(1, 8)
        assert round(encoded) == independent_count
        checks += 1
    return checks


if __name__ == "__main__":
    verify_boundaries()
    print(f"{verify_elimination()} elimination orders checked against direct sums.")
    print(f"{sum(verify_hardness(n) for n in range(1, 5))} positive hardness instances checked.")
