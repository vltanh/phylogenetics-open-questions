#!/usr/bin/env python3
"""Exact synthetic coalescent-history checks."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from component_histories import configurations, history_law, path_probability


def network(arcs, lengths=None):
    values = dict.fromkeys(arcs.split(), 1)
    values.update(lengths or {})
    return {tuple(edge): Fraction(value) for edge, value in values.items()}


def coal(edge, labels):
    return "coal", *edge, labels


def route(edge, labels):
    return "route", *edge, labels


def margin(law, kind):
    totals = defaultdict(Fraction)
    for history, mass in law.items():
        totals[tuple(mark for mark in history if mark[0] == kind)] += mass
    return dict(totals)


def check_path_weights():
    for number in range(1, 9):
        for survival in (Fraction(0), Fraction(1, 5), Fraction(2, 3), Fraction(1)):
            count = 1
            mass = Fraction(0)
            for finish in range(number, 0, -1):
                term = count * path_probability(number, finish, survival)
                assert term >= 0
                mass += term
                count *= comb(finish, 2)
            assert mass == 1
    for size, bell in enumerate((1, 2, 5, 15, 52, 203, 877)):
        states = configurations(size)
        assert len(states) == len(set(states)) == bell

    t = Fraction(2, 7)
    for start, finish in combinations(range(1, 5), 2):
        # Composition along a single specified ranked chain.
        assert path_probability(finish, start, t * t) == sum(
            path_probability(finish, middle, t) * path_probability(middle, start, t)
            for middle in range(start, finish + 1)
        )


def check_tree_and_one_gall():
    p = Fraction(2, 5)
    q = Fraction(3, 5)
    species = network("rs sa sv vb vc", {"sv": q})
    samples = {"a": [0], "b": [1], "c": [2]}
    above = ("", "r")
    law = history_law(species, samples, {})
    assert law == {
        tuple(sorted((coal(("s", "v"), 6), coal(above, 7)))): 1 - q,
        **{tuple(sorted((coal(above, merge), coal(above, 7)))): q / 3
           for merge in (3, 5, 6)},
    }

    edges = network("rs sp sq pa ph qb qh hc", {"sp": q, "sq": p})
    gamma = {("p", "h"): p, ("q", "h"): 1 - p}
    gall = history_law(edges, samples, gamma, mark_routes=True)
    expected = {}
    for arm, chance, survival, merge in (("p", p, q, 5), ("q", 1 - p, p, 6)):
        routing = route((arm, "h"), 4)
        early = coal(("s", arm), merge)
        expected[tuple(sorted((routing, early, coal(above, 7))))] = chance * (1 - survival)
        for first in (3, 5, 6):
            stem = coal(above, first), coal(above, 7)
            expected[tuple(sorted((routing, *stem)))] = chance * survival / 3
    assert gall == expected
    assert history_law(edges, samples, gamma) == margin(gall, "coal")
    assert sum(gall.values()) == 1


def check_correlated_boundary_messages():
    # Two lineages from one lower component. Each chooses an incoming arc;
    # when the choices disagree both messages must still come from the same split.
    gamma = {("p", "h"): Fraction(1, 3), ("q", "h"): Fraction(2, 3)}
    edges = network("rs sp sq pa ph qb qh hc", {"hc": Fraction(1, 2)})
    samples = {"a": [0], "b": [1], "c": [2, 3]}
    joint = history_law(edges, samples, gamma, mark_routes=True)
    assert joint == history_law(edges, samples, gamma, mark_routes=True, by_component=False)
    assert history_law(edges, samples, gamma) == margin(joint, "coal")
    assert sum(joint.values()) == 1
    assert all(mass >= 0 and sum(mark[0] == "coal" for mark in h) == 3
               for h, mass in joint.items())
    routing = margin(joint, "route")
    assert routing[tuple(sorted((route(("p", "h"), 4), route(("q", "h"), 8))))] == Fraction(1, 9)
    assert routing[(route(("p", "h"), 12),)] == Fraction(1, 6)


def check_second_reticulation_with_different_parent_components():
    edges = network("rs sp sq pa ph qh qv vb vk hk kc",
                    {"sp": Fraction(3, 4), "qh": Fraction(5, 7), "hk": Fraction(3, 4)})
    gamma = {("p", "h"): Fraction(2, 5), ("q", "h"): Fraction(3, 5),
             ("v", "k"): Fraction(1, 7), ("h", "k"): Fraction(6, 7)}
    samples = {"a": [0], "b": [1], "c": [2]}
    law = history_law(edges, samples, gamma, mark_routes=True)
    assert law == history_law(edges, samples, gamma, mark_routes=True, by_component=False)
    assert sum(law.values()) == 1
    routes = margin(law, "route")
    assert routes[(route(("v", "k"), 4),)] == Fraction(1, 7)
    for parent, expected in (("p", Fraction(12, 35)), ("q", Fraction(18, 35))):
        assert routes[tuple(sorted((route(("h", "k"), 4), route((parent, "h"), 4))))] == expected


if __name__ == "__main__":
    check_path_weights()
    check_tree_and_one_gall()
    check_correlated_boundary_messages()
    check_second_reticulation_with_different_parent_components()
    cyclic = network("ra bc cb bd ce")
    try:
        history_law(cyclic, {"a": [0]}, {})
    except ValueError as error:
        assert "acyclic" in str(error)
    else:
        raise AssertionError("disconnected directed cycle was accepted")
    print("PASS: exact branch identities, tree and gall history laws, split dependence and singleton component")
