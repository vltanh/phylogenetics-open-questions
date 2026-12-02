#!/usr/bin/env python3
"""Compare the lifted DP with direct gapped rows and projected affine runs."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, groupby, product
import json
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from affine_sp import AlignmentGraph, Line, diagram


def alignments(lengths):
    def walk(remaining, prefix):
        if not any(remaining):
            yield prefix
            return
        for take in product(*(range(2 if n else 1) for n in remaining)):
            if not any(take):
                continue
            mask = sum(bit << i for i, bit in enumerate(take))
            yield from walk(tuple(n - b for n, b in zip(remaining, take)), prefix + (mask,))
    return walk(tuple(lengths), ())


def direct_cost(words, masks, costs, weights):
    padded = []
    for i, word in enumerate(words):
        letters = iter(word)
        padded.append(tuple(next(letters) if mask & (1 << i) else "-" for mask in masks))
        assert not list(letters)
    a = b = 0
    for (x, y), weight in zip(combinations(padded, 2), weights):
        columns = [(s, t) for s, t in zip(x, y) if s + t != "--"]
        for kind, run in groupby(columns, key=lambda pair: 0 if "-" not in pair else 1 + (pair[0] == "-")):
            row = list(run)
            if kind:
                a += weight * (costs["open"][0] + len(row) * costs["extend"][0])
                b += weight * (costs["open"][1] + len(row) * costs["extend"][1])
            else:
                for s, t in row:
                    m = costs.get((s, t), costs["match" if s == t else "mismatch"])
                    a += weight * m[0]
                    b += weight * m[1]
    return Line(a, b)


def columns(path, d):
    offset = [0] * d
    for mask in path:
        yield tuple(offset), mask
        for i in range(d):
            offset[i] += (mask >> i) & 1


def departures(path, reference, d):
    ref = dict(columns(reference, d))
    return sum(x in ref and ref[x] != mask for x, mask in columns(path, d))


def compare_fixed(graph, costs, parameter, epsilon):
    solver = graph.solve(parameter)
    all_costs = {p: line.at(parameter) for p, line in costs.items()}
    best = min(all_costs.values(), default=None)
    assert solver.optimum == best
    expected = {p: score for p, score in all_costs.items() if score <= best + epsilon}
    found = list(solver.paths(epsilon))
    assert len(found) == len(expected)
    assert {p: score for score, p in found} == expected
    assert solver.count_optima() == sum(score == best for score in all_costs.values())
    assert solver.possible_columns(epsilon) == {c for p in expected for c in columns(p, len(graph.words))}
    if best is not None:
        on_face = {line for line in costs.values() if line.at(parameter) == best}
        assert solver.support() == (min(on_face, key=lambda t: t.slope), max(on_face, key=lambda t: t.slope))


def compare_diagram(graph, costs, left, right):
    cells = diagram(graph, left, right)
    if not costs:
        assert cells == []
        return 0, False
    lines = set(costs.values())
    intersections = {left, right}
    for u, v in combinations(lines, 2):
        if u.slope != v.slope:
            crossing = F(v.intercept - u.intercept) / (u.slope - v.slope)
            if left < crossing < right:
                intersections.add(crossing)
    breakpoints = {left, right}
    tie_with_middle = False
    for x in intersections - {left, right}:
        y = min(t.at(x) for t in lines)
        slopes = {t.slope for t in lines if t.at(x) == y}
        if len(slopes) > 1:
            breakpoints.add(x)
        tie_with_middle |= len(slopes) > 2
    assert {c.begin for c in cells if c.begin == c.end} == breakpoints
    probes = sorted(intersections)
    probes += [(a + b) / 2 for a, b in zip(probes, probes[1:])]
    for x in probes:
        [cell] = [c for c in cells if c.begin < x < c.end or c.begin == x == c.end]
        y = min(t.at(x) for t in lines)
        found = {p for _, p in graph.solve(cell.representative).paths()}
        assert found == {path for path, line in costs.items() if line.at(x) == y}
    return len(probes), tie_with_middle


def check():
    defaults = {"open": (1, 0), "extend": (1, 0), "match": (0, 0), "mismatch": (3, 0)}
    words = ("AA", "AA", "A")
    reference = (3, 4, 3)
    substitutions = (reference, (2, 1, 4, 3), (3, 4, 1, 2), (2, 1, 4, 1, 2))
    scores = [direct_cost(words, masks, defaults, (1, 1, 1)).intercept for masks in substitutions]
    classes = [departures(masks, reference, 3) for masks in substitutions]
    assert scores == [12, 16, 16, 19] and classes == [0, 1, 1, 2]
    constrained = AlignmentGraph(words, reference=reference, departures=1).solve(0)
    global_best = AlignmentGraph(words).solve(0).optimum
    assert list(constrained.paths(baseline=global_best - 1)) == []
    for epsilon in (0, 2):
        expected_near = {path for path in alignments(map(len, words))
                         if departures(path, reference, 3) == 1
                         and direct_cost(words, path, defaults, (1, 1, 1)).intercept <= global_best + epsilon}
        assert expected_near == {path for _, path in constrained.paths(epsilon, baseline=global_best)}
        assert constrained.possible_columns(epsilon, baseline=global_best) == {
            col for path in expected_near for col in columns(path, 3)}
    anchored_words = ("AA", "AA", "B", "ABA")
    anchored_reference = (11, 12, 11)
    anchored_edits = (anchored_reference, (10, 1, 12, 11), (11, 12, 1, 10), (10, 1, 12, 1, 10))
    anchored_weights = (1, F(1, 4), 1, F(1, 4), 1, 1)
    anchored_costs = dict(defaults, mismatch=(9, 0))
    anchored_scores = [direct_cost(anchored_words, p, anchored_costs, anchored_weights).intercept
                       for p in anchored_edits]
    assert anchored_scores == [11, 19, 19, 26]
    assert [departures(p, anchored_reference, 4) for p in anchored_edits] == [0, 1, 1, 2]
    assert min(direct_cost(anchored_words, p, anchored_costs, anchored_weights).intercept
               for p in alignments(map(len, anchored_words))) == 11
    rng = random.Random(235)
    families = fixed = probes = high_ties = 0
    cases = [(words, defaults, (1, 1, 1), reference), (("", "", ""), defaults, (1, 1, 1), ())]
    for i in range(56):
        d = 4 if i % 3 == 0 else 3
        items = tuple("".join(rng.choices("AB", k=rng.randrange(3))) for _ in range(d))
        costs = {
            "open": (F(rng.randrange(4), 3), rng.randrange(3)),
            "extend": (rng.randrange(3), rng.randrange(-1, 2)),
            "match": (rng.randrange(-2, 2), rng.randrange(-2, 3)),
            "mismatch": (rng.randrange(1, 5), rng.randrange(-2, 3)),
        }
        if i % 5 == 0:
            costs["A", "B"] = (F(3, 2), -2)
        weights = tuple(rng.choice((0, 1, 2, F(1, 2))) for _ in combinations(items, 2))
        ref = rng.choice(tuple(alignments(map(len, items))))
        cases.append((items, costs, weights, ref))
    for words, costs, weights, reference in cases:
        all_paths = {p: direct_cost(words, p, costs, weights) for p in alignments(map(len, words))}
        grouped = defaultdict(dict)
        for p, line in all_paths.items():
            grouped[departures(p, reference, len(words))][p] = line
        for d in (None, 0, 1, 2):
            kw = dict(gap_open=costs["open"], gap_extend=costs["extend"], match=costs["match"],
                      mismatch=costs["mismatch"], pair_weights=weights)
            if ("A", "B") in costs:
                kw["substitution"] = {"A": {"B": costs["A", "B"]}}
            if d is not None:
                kw.update(reference=reference, departures=d)
            graph = AlignmentGraph(words, **kw)
            expected = grouped[d] if d is not None else all_paths
            families += 1
            for t, epsilon in ((F(0), F(0)), (F(1, 3), F(2)), (F(1), F(1, 2))):
                compare_fixed(graph, expected, t, epsilon)
                fixed += 1
            count, tie = compare_diagram(graph, expected, F(-1, 2), F(3, 2))
            probes += count
            high_ties += int(tie)
    assert high_ties
    print(json.dumps({"alignment_families": families, "fixed_checks": fixed,
                      "diagram_points_and_intervals": probes, "families_with_breakpoint_only_slopes": high_ties,
                      "two_excursion_fixture_scores": scores,
                      "optimal_reference_fixture_scores": [int(cost) for cost in anchored_scores]}, indent=2))


if __name__ == "__main__":
    check()
