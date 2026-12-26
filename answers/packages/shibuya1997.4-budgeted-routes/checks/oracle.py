"""Boundary checks for the exact threshold and tariff sweep."""

from fractions import Fraction as F
import json
from pathlib import Path

from verify import RouteProblem, check_case, sweep


def check_open_cells():
    # The optimum has two interior breakpoints. The fourth line is never
    # optimal and touches the tolerance exactly at the first breakpoint.
    roads = [
        ("S", "T", 1, 0, 4),
        ("S", "T", 1, 2, 2),
        ("S", "T", 1, 6, 0),
        ("S", "T", 1, 2, 3),
        ("S", "T", 1, 2, 3),
    ]
    result, _, _ = check_case(roads, "S", "T", 1, F(1), (F(0), F(3)))
    checkpoints = [row["tariff"] for row in result["checkpoints"]]
    assert checkpoints == [0, 1, 2, 3]
    assert [cell["optimum_line"] for cell in result["open_cells"]] == [(0, 4), (2, 2), (6, 0)]
    intervals = {row["road_indices"]: row["tariff_interval"] for row in result["routes"]}
    assert intervals[3,] == intervals[4,] == (1, 1)


def check_first_arrival():
    roads = [
        ("S", "A", 1, 0, 0),
        ("S", "A", 1, 1, 0),
        ("A", "S", 1, 0, 0),
        ("A", "T", 1, 0, 0),
        ("T", "A", 1, 0, 0),
    ]
    paths, _, _ = check_case(roads, "S", "T", 4, F(1), (F(2), F(2)))
    actual = {path["road_indices"] for path in paths["routes"]}
    assert actual == {(0, 3), (1, 3), (0, 2, 0, 3), (0, 2, 1, 3), (1, 2, 0, 3)}
    empty = sweep(RouteProblem(roads, "T", "T", 0), 0, 1, 0)
    assert [row["road_indices"] for row in empty["routes"]] == [()]
    unavailable = RouteProblem(roads, "S", "T", 1)
    assert unavailable.solve(0).optimum is None


if __name__ == "__main__":
    check_open_cells()
    check_first_arrival()
    expected = json.loads((Path(__file__).resolve().parent / "network.json").read_text())
    assert RouteProblem(**expected).solve(2).optimum == 10
    print("Exact open cells, singleton validity, distinct parallel roads, and first-arrival routes passed.")
