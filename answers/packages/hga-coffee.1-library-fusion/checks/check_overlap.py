"""Enumerate profile grid paths and count pair-projection terms literally."""

from fractions import Fraction
from itertools import combinations
from copy import deepcopy

from library import read_segment
from optimize import maximize, robust


def numbered_columns(rows):
    result = []
    positions = [0] * len(rows)
    for symbols in zip(*rows.values()):
        column = []
        for i, symbol in enumerate(symbols):
            if symbol != "-":
                positions[i] += 1
            column.append(positions[i] if symbol != "-" else 0)
        result.append(tuple(column))
    return result


def grid_paths(left, right, i=0, j=0):
    if i == len(left) and j == len(right):
        yield (), ()
    if i < len(left):
        for path, chain in grid_paths(left, right, i + 1, j):
            yield (left[i], *path), chain
    if j < len(right):
        for path, chain in grid_paths(left, right, i, j + 1):
            yield (right[j], *path), chain
    if i < len(left) and j < len(right):
        joined = tuple(a + b for a, b in zip(left[i], right[j]))
        for path, chain in grid_paths(left, right, i + 1, j + 1):
            yield (joined, *path), ((i, j), *chain)


def projection_totals(spec, columns):
    names = tuple(spec["rows"])
    global_support = local_support = length = Fraction(0)
    for record in spec["library"]:
        i, j = (names.index(name) for name in record["rows"])
        weight = record["weight"]
        pairs = [(col[i], col[j]) for col in columns if col[i] or col[j]]
        length += weight * len(pairs)
        channel_totals = []
        for channel in ("global", "local"):
            atoms = record[channel]
            mass = sum(atom["mass"] for atom in atoms)
            agreeing = sum(atom["mass"] for atom in atoms for pair in pairs
                           if pair in atom["matches"])
            channel_totals.append(weight * agreeing / mass)
        global_support += channel_totals[0]
        local_support += channel_totals[1]
    return global_support, local_support, length


def check(spec):
    problem = read_segment(spec)
    start, stop = spec["window"]
    columns = numbered_columns(spec["rows"])
    left_names = set(spec["left"])
    profiles = []
    for names in (left_names, set(spec["rows"]) - left_names):
        projected = [tuple(p if name in names else 0 for name, p in zip(spec["rows"], col))
                     for col in columns[start:stop]]
        profiles.append(tuple(col for col in projected if any(col)))

    values = {}
    low, high = Fraction(1, 5), Fraction(4, 5)
    probes = low, Fraction(1, 2), high
    for path, chain in grid_paths(*profiles):
        expected = projection_totals(spec, (*columns[:start], *path, *columns[stop:]))
        actual = problem.components(chain)
        assert (actual.global_support, actual.local_support, actual.length) == expected
        assert projection_totals(spec, problem.alignment(chain)) == expected
        g, l, length = expected
        scores = tuple(((1 - t) * g + t * l) / length for t in probes)
        if chain in values:
            assert values[chain] == scores
        values[chain] = scores

    for i, t in enumerate(probes):
        score, chain = maximize(problem, t)
        assert score == values[chain][i] == max(row[i] for row in values.values())
    best = max(min(row[0], row[2]) for row in values.values())
    for bound in (0, 1, None):
        result = robust(problem, low, high, bound)
        assert result.lower == min(values[result.pairs][0], values[result.pairs][2])
        assert result.lower <= best <= result.upper
        assert result.endpoint_dominance == all(
            values[result.pairs][i] >= values[problem.previous][i] for i in (0, 2))
        if bound is None:
            assert result.lower == best == result.upper

    return problem


def main():
    spec = {"rows": {"x": "X-YY-Z", "y": "-AB-CD", "z": "D-E-F-", "w": "--G-HI"},
            "left": ["y", "w"], "window": [1, 5], "library": []}
    for index, (a, b) in enumerate(combinations(spec["rows"], 2)):
        length = min(len(spec["rows"][name].replace("-", "")) for name in (a, b))
        diagonal = [(i, i) for i in range(1, length + 1)]
        shifted = [(i, i + 1) for i in range(1, length)]
        spec["library"].append({
            "rows": [a, b], "weight": Fraction(index, 3),
            "global": [{"mass": Fraction(2, 3), "matches": diagonal},
                       {"mass": Fraction(1, 3), "matches": shifted}],
            "local": [{"mass": Fraction(1, 3), "matches": diagonal},
                      {"mass": Fraction(1, 3), "matches": diagonal},
                      {"mass": Fraction(2, 3), "matches": shifted},
                      {"mass": Fraction(1, 3), "matches": []}],
        })
    problem = check(spec)
    for invalid in (
        ((0, 0), (0, 1)), ((0, 0), (1, 0)), ((0, 1), (1, 0)),
        ((-1, 0),), ((0, len(problem.right)),), ((False, 0),),
    ):
        for operation in (problem.components, problem.alignment):
            try:
                operation(invalid)
            except ValueError:
                pass
            else:
                raise AssertionError(f"Invalid profile chain accepted: {invalid!r}")
    for window in ([1, 2], [3, 4], [0, 6]):
        spec["window"] = window
        check(spec)

    # Dividing a channel atom into coextensive alternatives preserves all terms.
    changed = deepcopy(spec)
    atom = changed["library"][1]["global"].pop(0)
    changed["library"][1]["global"].extend(
        {"mass": atom["mass"] / 2, "matches": atom["matches"]} for _ in range(2)
    )
    assert read_segment(changed) == read_segment(spec)
    print("Verified overlap, term counts, empty profiles and invalid chains")


if __name__ == "__main__":
    main()
