#!/usr/bin/env python3
"""Hand-verifiable fixtures for the exact LP enumerator and failure modes."""
from fractions import Fraction as Q
import json
from exact_realization import realize, solve_topology, solve_square


def main():
    assert solve_square([[1, 1], [1, -1]], [3, 1]) == (Q(2), Q(1))
    assert solve_square([[1, 1], [2, 2]], [3, 6]) is None
    pair = {frozenset((0, 1)): Q(7, 3)}
    out = realize(2, pair, 2)
    assert out["length"] == "7/3" and out["status"].startswith("global:")
    star_data = {frozenset((0, 1)): Q(2), frozenset((0, 2)): Q(2),
                 frozenset((1, 2)): Q(2), frozenset((0, 1, 2)): Q(3)}
    star = solve_topology(4, [(0, 3), (1, 3), (2, 3)], star_data)
    assert star is not None and star[0] == 3 and set(star[1].values()) == {Q(1)}
    bad = dict(star_data)
    bad[frozenset((0, 1, 2))] = Q(1)
    assert solve_topology(4, [(0, 3), (1, 3), (2, 3)], bad) is None
    # A triangle realizes all pair distances two, at cost six. It cannot realize
    # the triple value three; hidden vertices matter in this fixture.
    assert solve_topology(3, [(0, 1), (0, 2), (1, 2)], star_data) is None
    print(json.dumps({"fixtures": 6, "exact_rational": True, "pair": out,
                      "hidden_star_length": "3", "infeasible_topologies_rejected": 2}, indent=2))


if __name__ == "__main__":
    main()
