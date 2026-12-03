"""Independent full-tree column calculations and exhaustive local alignments."""

import argparse
from functools import cache
from itertools import product
from math import prod
from pathlib import Path
import json
import subprocess
import sys

from local_pip import (ALPHABET, Neighborhood, Q, Result, compare_scaled, compare_value,
                       leaves, local_search, parse_edge, parse_tree, ranked)


def flat_tree(arms, partner, stems, inner):
    return ((stems[0], arms[0]), (stems[partner], arms[partner]),
            (inner, tuple((stems[i], arms[i]) for i in (1, 2, 3) if i != partner)))


def evolve(parent, child, edge):
    s, d = edge
    if parent == "-":
        return Q(child == "-")
    if child == "-":
        return 1 - s
    return s * (Q(1, 4) * (1 - d) + (d if parent == child else 0))


@cache
def direct_probability(tree, residues):
    """Sum over state assignments explicitly, with a living stationary start."""
    if isinstance(tree, str):
        return Q(1, 4) if residues[0] != "-" else Q(0)
    internal = []
    edges = []

    def build(node):
        if isinstance(node, str):
            return node
        index = len(internal)
        internal.append(index)
        for edge, child in node:
            child_id = build(child)
            edges.append((index, child_id, edge))
        return index

    build(tree)
    known = dict(zip(leaves(tree), residues))
    result = Q(0)
    for states in product(*(ALPHABET if i == 0 else ALPHABET + "-" for i in internal)):
        assignment = known | dict(enumerate(states))
        result += Q(1, 4) * prod(evolve(assignment[parent], assignment[child], edge)
                                for parent, child, edge in edges)
    return result


def births(tree):
    if not isinstance(tree, str):
        for edge, child in tree:
            yield edge[0], child
            yield from births(child)


def direct_visible(tree):
    def visible(child):
        return 1 - direct_probability(child, ("-",) * len(leaves(child)))
    return visible(tree) + sum((1 - s) * visible(child) for s, child in births(tree))


def direct_marked(tree, column):
    nonempty = {leaf for leaf, base in column.items() if base != "-"}

    def probability(child):
        return direct_probability(child, tuple(column.get(leaf, "-") for leaf in leaves(child)))

    return probability(tree) + sum((1 - s) * probability(child) for s, child in births(tree)
                                   if nonempty <= set(leaves(child)))


def as_column(neighborhood, placement):
    result = {}
    for i, index in enumerate(placement):
        if index != -1:
            result.update(zip(neighborhood.names[i], neighborhood.columns[i][index]))
    return result


def paths(start, remaining):
    if not any(remaining):
        yield ()
        return
    for move in product(*(range(2) if i else range(1) for i in remaining)):
        if any(move):
            marked = tuple(i if bit else -1 for i, bit in zip(start, move))
            rest = tuple(i - bit for i, bit in zip(remaining, move))
            next_position = tuple(i + bit for i, bit in zip(start, move))
            for path in paths(next_position, rest):
                yield (marked,) + path


def all_placements(neighborhood):
    def extend(block, prefix):
        if block == len(neighborhood.sizes):
            yield prefix
            return
        anchor = (neighborhood.anchors[block],) if block < len(neighborhood.anchors) else ()
        for piece in paths(neighborhood.starts[block], neighborhood.sizes[block]):
            yield from extend(block + 1, prefix + piece + anchor)
    return extend(0, ())


def load(name):
    return json.loads(Path(__file__).with_name(name).read_text())


def parse(spec):
    arms = tuple(parse_tree(tree) for tree in spec["arms"])
    n = Neighborhood(arms, spec["alignment"], spec.get("anchors", ()))
    stems, inner = tuple(map(parse_edge, spec["stems"])), parse_edge(spec["central"])
    return arms, n, stems, inner


def verify(long_witness=False):
    checked_columns = checked_paths = 0
    samples = [load("example.json"), {
        "arms": ["A", "B", "C", "D"], "alignment": {"A": "A-", "B": "AC", "C": "--", "D": "GA"},
        "stems": [["4/5", "1/2"], "4/5", "9/10", "4/5"], "central": ["9/10", "1/2"]
    }]
    if long_witness:
        samples.append(load("joint-example.json"))
    for spec in samples:
        arms, neighborhood, stems, inner = parse(spec)
        options = [(i, stems, inner) for i in (1, 2, 3)]
        exact_best = []
        for option in options:
            tree = flat_tree(arms, *option)
            mass = direct_visible(tree)
            area, weight = neighborhood.scorer(*option)
            assert mass == area
            if len(leaves(tree)) == 4 and option[0] == 1:
                assert sum(direct_marked(tree, dict(zip(leaves(tree), col)))
                           for col in product(ALPHABET + "-", repeat=4) if set(col) != {"-"}) == mass
            computed = {}
            reference = {}
            rechecks = 0
            partner, _, _ = option
            reversed_root = tuple((stems[i], arms[i]) for i in (1, 2, 3) if i != partner)
            reversed_root += ((inner, ((stems[0], arms[0]), (stems[partner], arms[partner]))),)
            assert direct_visible(reversed_root) == mass
            for path in all_placements(neighborhood):
                for column in path:
                    if column not in computed:
                        observed = as_column(neighborhood, column)
                        direct = direct_marked(tree, observed)
                        if rechecks < 20:
                            assert direct_marked(reversed_root, observed) == direct
                            rechecks += 1
                        computed[column] = direct / mass
                        assert computed[column] == weight(column)
                        checked_columns += 1
                value = prod(computed[col] for col in path)
                width = len(path)
                if width not in reference or value > reference[width].weight:
                    reference[width] = Result(value, width, path)
                checked_paths += 1
            lengths = reference.keys()
            assert min(lengths) == neighborhood.minimum
            assert max(lengths) == neighborhood.maximum
            best = ranked(reference.values())
            exact = neighborhood.candidate(*option, counted=True)
            quick = neighborhood.candidate(*option)
            assert compare_value(best, exact) == 0
            assert quick.weight == max(c.weight for c in reference.values())
            assert compare_scaled(neighborhood.maximum * quick.coefficient()**2, 2 * quick.width,
                                  neighborhood.minimum * best.coefficient()**2, 2 * best.width) >= 0
            exact_best.append(exact)
        picked, exact, before, _, verified = local_search(neighborhood, options, options[0], exact=True)
        assert verified and compare_value(exact, ranked(exact_best)) == 0
        assert compare_value(exact, before) >= 0
        assert picked in options
    return checked_columns, checked_paths


def verify_joint_witness():
    spec = load("joint-example.json")
    _, neighborhood, stems, inner = parse(spec)
    old = neighborhood.candidate(1, stems, inner, counted=True)
    assert old.placement == tuple(neighborhood.original)
    for i in (2, 3):
        _, weight = neighborhood.scorer(i, stems, inner)
        frozen = Result(prod(weight(col) for col in old.placement), old.width, old.placement)
        assert compare_value(frozen, old) < 0
    candidate, result, _, _, verified = local_search(
        neighborhood, [(i, stems, inner) for i in (1, 2, 3)], (1, stems, inner), exact=True)
    assert verified and candidate[0] == 2 and compare_value(result, old) > 0
    assert result.width == 3 and old.width == 4
    app = Path(__file__).with_name("local_pip.py")
    response = subprocess.run([sys.executable, str(app),
                               str(Path(__file__).with_name("joint-example.json")), "--exact"],
                              check=True, capture_output=True, text=True)
    parsed = json.loads(response.stdout)
    assert parsed["partner"] == 2 and parsed["strict_improvement"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exhaustive-witness", action="store_true")
    args = parser.parse_args()
    columns, alignments = verify(args.exhaustive_witness)
    verify_joint_witness()
    print(f"Checked {columns} full-tree PIP marked intensities and {alignments} exhaustive placements")
    print("Checked optimized scores, the likelihood-ratio guarantee and a strict joint-only improvement")
