"""A hybrid trio with overlapping metric charts and unequal parental hazards."""
from dataclasses import replace
from fractions import Fraction as Q
from math import exp, isclose, sqrt

from density import SpeciesModel, rooted_from_metric, weighted_unrooted
from histories import evaluate, History


A, B, C, AB, ABC = map(frozenset, ("A", "B", "C", "AB", "ABC"))
tree = (("A", "B"), "C")
gamma = Q(2, 5)
# A reaches either parental population at time 1. B and C meet at 3.
zeros = dict.fromkeys((A, B, C, AB), Q(0))
unit = {AB: Q(1), ABC: Q(1)}


def graph(a, b, c):
    return {A: {AB: Q(a)}, B: {AB: Q(b)}, C: {AB: Q(c)},
            AB: {A: Q(a), B: Q(b), C: Q(c)}}


def ancestral(weight, rate):
    return History(tree, zeros, unit, unit, weight,
                   lambda t: 3 < t[AB] < t[ABC],
                   lambda t: 2 * rate + 3 * (t[AB] - 3) + t[ABC] - t[AB])


def main():
    left = ancestral(gamma, 1)
    right = ancestral(1 - gamma, 2)
    early = History(tree, zeros, unit, unit, gamma,
                    lambda t: 1 < t[AB] < 3 < t[ABC],
                    lambda t: t[AB] - 1 + t[ABC] - 3)
    cells = [left, right, early]
    terms, value = evaluate(graph(4, 4, 6), cells)
    assert [t["hazard"] for t in terms] == [6, 8]
    assert all(t["times"] == {AB: 4, ABC: 5} and t["jacobian_squared"] == 8 for t in terms)
    assert isclose(exp(value), (gamma * exp(-6) + (1 - gamma) * exp(-8)) / sqrt(8))
    terms, value = evaluate(graph(2, 2, 8), cells)
    assert len(terms) == 1 and terms[0]["prefactor"] == gamma
    assert isclose(exp(value), gamma * exp(-3) / sqrt(8))
    assert evaluate(graph(2, 2, 8), [right]) == ([], float("-inf"))
    # Path A has two extra units of length accrued before its first merger.
    change = dict(zeros)
    change[A] = Q(2)
    long_path = replace(right, constant=change)
    terms, value = evaluate(graph(6, 4, 6), [left, long_path])
    assert len(terms) == 1 and terms[0]["times"] == {AB: 4, ABC: 5}
    assert terms[0]["prefactor"] == 1 - gamma
    # Cross-check scaling and a nonzero internal offset independently.
    change[AB] = Q(1)
    scaled = replace(right, mutation={AB: Q(2), ABC: Q(3)}, constant=change)
    terms, value = evaluate(graph(10, 8, 23), [scaled])
    assert terms[0]["times"] == {AB: 4, ABC: 5}
    assert terms[0]["jacobian_squared"] == 8 * 36

    # Reject an asymmetric graph and an invalid suppressed root.
    bad = graph(1, 1, 3)
    bad[A][AB] = Q(2)
    rates = {A: Q(1)}
    model = SpeciesModel("A", {}, rates, rates)
    for fail in (lambda: rooted_from_metric(bad, dict.fromkeys("ABC", 0)),
                 lambda: weighted_unrooted(tree, {AB: Q(4), ABC: Q(3)},
                                            model, dict.fromkeys("ABC", "A"))):
        try:
            fail()
        except ValueError:
            continue
        raise AssertionError("Invalid metric accepted")
    print("Overlapping histories, order constraints, offsets, rate scaling and rejection passed.")


if __name__ == "__main__":
    main()
