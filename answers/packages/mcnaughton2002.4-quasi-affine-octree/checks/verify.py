"""Independently score alignments and replay octree regenerations."""
from functools import cache
from itertools import combinations, groupby, product
from json import dumps
from pathlib import Path
from random import Random

from align import Octree, Problem, ProjectedBound, astar, dense_suffix, render


def substitution(left, right):
    return -2 if left == right else 5


@cache
def alignments(rows):
    """Enumerate letter columns independently of the integer-mask search."""
    if not any(rows):
        return ((),)
    possibilities = [[None, row[0]] if row else [None] for row in rows]
    result = []
    for column in product(*possibilities):
        if any(letter is not None for letter in column):
            tails = tuple(row[int(letter is not None):] for row, letter in zip(rows, column))
            result.extend((column,) + tail for tail in alignments(tails))
    return tuple(result)


def oracle_score(problem, columns, previous=0):
    cost = 0
    for (i, j), weight in problem.weights.items():
        directions = [(previous >> i & 1) - (previous >> j & 1)]
        base = 0
        for column in columns:
            left, right = column[i], column[j]
            direction = int(left is not None) - int(right is not None)
            directions.append(direction)
            if direction:
                base += problem.extension
            elif left is not None:
                base += problem.substitution(left, right)
        runs = groupby(directions)
        next(runs)
        cost += weight * (base + problem.opening * sum(kind != 0 for kind, _ in runs))
    return cost


def check_octrees():
    queries, states = 0, 0
    random = Random(274)
    words = ("", "A", "B", "AB", "BA")
    for rows in product(words, repeat=3):
        weights = {(0, 1): 1, (0, 2): 2, (1, 2): 3}
        problem = Problem(rows, substitution, 6, 2, weights)
        reference = dense_suffix(problem)
        coordinates = list(reference)
        for leaf in (1, 2, 3):
            tree = Octree(problem, leaf)
            random.shuffle(coordinates)
            for coordinate in coordinates + coordinates[::-1]:
                assert tree.values(coordinate) == reference[coordinate]
                queries += 1
        for coordinate, values in reference.items():
            suffixes = tuple(row[i:] for row, i in zip(rows, coordinate))
            paths = alignments(suffixes)
            for previous, value in enumerate(values):
                assert value == min(oracle_score(problem, path, previous) for path in paths)
                states += 1
    problem = Problem(("A" * 12, "B" * 7, "ABA"), substitution, 5, 1)
    tree = Octree(problem, 1)
    reference = dense_suffix(problem)
    queries_adversarial = [(0, 0, 0), (12, 7, 3), (0, 7, 0), (11, 2, 3)] * 4
    for coordinate in queries_adversarial:
        assert tree.values(coordinate) == reference[coordinate]
    return {"queries": queries + len(queries_adversarial), "independent_suffix_states": states,
            "alternating_octants_retained_cells": tree.retained_cells(),
            "alternating_octants_regenerated_cells": tree.recomputed_cells}


def check_astar():
    edges, witness_count, strict_count = 0, 0, 0
    problems = list(product(("", "A", "BB"), repeat=4)) + [
        ("AB", "B", "B", "A", "AB"),
        ("BA", "", "AA", "BB", "A"),
    ]
    for rows in problems:
        weights = {pair: i % 3 for i, pair in enumerate(combinations(range(len(rows)), 2), start=1)}
        problem = Problem(rows, substitution, 3, 1, weights)
        triples = [(0, 1, 2)] if len(rows) == 4 else [(0, 1, 2), (2, 3, 4)]
        bound = ProjectedBound(problem, triples, leaf_side=1)
        pairs = ProjectedBound(problem)
        exact = dense_suffix(problem)
        bounded = {x: tuple(bound(x, p) for p in range(problem.mask_count)) for x in exact}
        for x, exact_values in exact.items():
            for p, h in enumerate(bounded[x]):
                assert pairs(x, p) <= h <= exact_values[p]
                if pairs(x, p) < h:
                    strict_count += 1
                for mask, nxt in problem.moves(x):
                    assert h <= problem.step(x, p, mask) + bounded[nxt][mask]
                    edges += 1
        score, trace = astar(problem, bound)
        expected = min(oracle_score(problem, path) for path in alignments(rows))
        assert score == expected
        aligned = render(rows, trace)
        assert tuple(row.replace("-", "") for row in aligned) == rows
        columns = tuple(tuple(None if x == "-" else x for x in column) for column in zip(*aligned))
        assert oracle_score(problem, columns) == score
        witness_count += 1
    assert strict_count
    return {"consistency_edges": edges, "optimal_witnesses": witness_count,
            "strict_improvements_over_conditioned_pairs": strict_count}


def boundary_examples():
    problem = Problem(("AA", "B"), lambda x, y: 0 if x == y else 20, 5, 1)
    table = dense_suffix(problem)
    position, previous = (1, 0), 1
    nxt = (2, 0)
    fresh = table[position][0]
    true = table[position][previous]
    free_before, free_after = min(table[position]), min(table[nxt])
    assert (fresh, true, free_before, free_after) == (12, 7, 7, 1)
    assert free_before > problem.step(position, previous, 1) + free_after
    nested = Problem(("AA", "", "B"), substitution, 5, 1,
                     {(0, 1): 1, (0, 2): 0, (1, 2): 0})
    columns = (("A", None, None), (None, None, "B"), ("A", None, None))
    assert oracle_score(nested, columns) == 12
    return {"fresh_suffix": fresh, "conditioned_suffix": true,
            "free_first_before": free_before, "free_first_after": free_after,
            "pair_reopened_after_double_gap": oracle_score(nested, columns)}


def main():
    results = {"octrees": check_octrees(), "astar": check_astar(),
               "boundary_examples": boundary_examples()}
    return dumps(results, indent=2, sort_keys=True) + "\n"


if __name__ == "__main__":
    result = main()
    assert Path(__file__).with_name("results.json").read_text() == result
    print(result, end="")
