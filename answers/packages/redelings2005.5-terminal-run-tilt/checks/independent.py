#!/usr/bin/env python3
"""Check terminal-run laws by decomposing synthetic words at their matches."""

from fractions import Fraction as Q
from itertools import product

from verify import EMPTY, START, STEP, STOP, base_weight, count_runs, dynamic_endpoint, marginal


def decomposed_normalizer(eta):
    """Separate no-match words and use first-return excursions between matches."""
    c = STEP["I"]["I"]
    b = STEP["I"]["D"]
    start_gap_mass = 2 * eta * START
    gap_to_match = STEP["I"]["M"]
    match_to_gap = 2 * STEP["M"]["I"]

    tilted_gap_sum = 1 / (1 - c - eta * b)
    base_gap_sum = 1 / (1 - c - b)
    no_match = start_gap_mass * tilted_gap_sum * STOP["I"]

    begin = START + start_gap_mass * tilted_gap_sum * gap_to_match
    end = STOP["M"] + eta * match_to_gap * tilted_gap_sum * STOP["I"]
    match_return = STEP["M"]["M"] + match_to_gap * base_gap_sum * gap_to_match
    return EMPTY + no_match + begin * end / (1 - match_return)


def first_endpoint_one(eta):
    """Anchor the unique marked emission in a word D* I D* or D* M D*."""
    leading_d = eta * START / (1 - STEP["D"]["D"])
    trailing_d = eta * STOP["D"] / (1 - STEP["D"]["D"])
    mass = 0
    for x in "IM":
        anchor = eta if x == "I" else 1
        to_x = anchor * (START + leading_d * STEP["D"][x])
        after_x = STOP[x] + STEP[x]["D"] * trailing_d
        mass += to_x * after_x
    return mass


def gaps_only_mass(eta, length):
    """Use an independent iteration by final gap for the no-match component."""
    last_i = last_d = eta * START
    for _ in range(length - 1):
        last_i, last_d = (
            last_i * STEP["I"]["I"] + last_d * eta * STEP["D"]["I"],
            last_d * STEP["D"]["D"] + last_i * eta * STEP["I"]["D"],
        )
    return last_i * STOP["I"] + last_d * STOP["D"]


def inspect_boundary():
    critical = (1 - STEP["I"]["I"]) / STEP["I"]["D"]
    base = gaps_only_mass(critical, 1)
    assert base > 0
    for length in range(1, 11):
        assert gaps_only_mass(critical, length) == base
        assert gaps_only_mass(critical + 1, length + 1) > gaps_only_mass(critical + 1, length)


def column_words(n, m):
    """Enumerate all entire words of bounded length and filter by endpoints."""
    for size in range(max(n, m), n + m + 1):
        for labels in product("MID", repeat=size):
            if size - labels.count("D") == n and size - labels.count("I") == m:
                yield "".join(labels)


def run_start_count(word):
    starts = [
        j for j, x in enumerate(word)
        if x != "M" and (not j or word[j - 1] != x)
    ]
    return sum("M" not in word[:j] or "M" not in word[j:] for j in starts)


def verify():
    inspect_boundary()
    for eta in (Q(1, 3), Q(1), Q(19, 7), Q(599, 100)):
        normal, phi = marginal(eta, 2)
        assert normal == decomposed_normalizer(eta)
        assert normal * phi[1] == first_endpoint_one(eta)
        for n, m in product(range(4), repeat=2):
            expected = Q(0)
            for word in column_words(n, m):
                runs = run_start_count(word)
                assert runs == count_runs(word)
                expected += base_weight(word) * eta**runs
            assert expected == dynamic_endpoint(eta, n, m)

        a, b = "IMMM", "MIMM"
        assert (base_weight(a) * eta**count_runs(a)) / (base_weight(b) * eta**count_runs(b)) == (
            base_weight(a) / base_weight(b) * eta
        )
    print("Independent endpoint, normalizer and sharp boundary checks passed.")


if __name__ == "__main__":
    verify()
