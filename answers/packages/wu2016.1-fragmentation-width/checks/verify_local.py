"""Compare separated rows, direct tables and labelled histories exactly."""

import json
import subprocess
import sys
from fractions import Fraction as Q
from itertools import product
from math import factorial
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import ordinary, partial_fraction, trees

from algorithm import Population, branch_transfer, from_topology, probability
from scheduled import branch_grid, expand, pack, scheduled


def grid_test():
    for n in range(1, 8):
        for x in (Q(1), Q(0), Q(3, 7)):
            grid = list(branch_grid(n, x))
            for a in range(n + 1):
                for d in range(n + 1):
                    target = partial_fraction(a, a - d, x) if d < a else Q(0)
                    value = sum((c * i**a * j**d for i, j, c in grid), Q(0))
                    assert value == target * factorial(d), (n, x, a, d, value, target)
    rows = [
        (Q(-2, 3), ({1: Q(1), 3: Q(-1)}, {2: Q(-1), 1: Q(1, 2)})),
        (Q(1), ({2: Q(1, 5)}, {1: Q(1)})),
    ]
    for x in (Q(1), Q(0), Q(3, 7)):
        assert pack(expand(rows, 5, x)) == branch_transfer(pack(rows), x)


def concatenate(parts):
    result, *rest = parts
    for tree in rest:
        result = result, tree
    return result


def wide(k, block):
    triples = [(f"a{block}.{i}", f"b{block}.{i}", f"c{block}.{i}") for i in range(k)]
    gene = concatenate([((a, b), c) for a, b, c in triples])
    left, right, companion = map(concatenate, zip(*triples))
    return gene, ((left, right), companion)


def topology_test():
    for n in range(2, 5):
        cases = trees(tuple(map(str, range(n))))
        for gene, topology in product(cases, repeat=2):
            species = from_topology(topology)
            expected = ordinary(gene, species)
            for threshold in (1, 2, n):
                actual, _ = scheduled(gene, species, cut_volume=threshold)
                assert actual == expected, (gene, topology, threshold)
    mapping = {str(i): str(i // 2) for i in range(6)}
    for x in (Q(0), Q(1), Q(2, 3)):
        species = Population(
            children=(
                Population(
                    children=(Population("0", survival=x), Population("1", survival=Q(3, 4))),
                    survival=Q(2, 5),
                ),
                Population("2", survival=x),
            )
        )
        for gene in trees(tuple(mapping))[::137]:
            actual, _ = scheduled(gene, species, mapping)
            assert actual == ordinary(gene, species, mapping)
    for evaluator in (probability, scheduled):
        for bad in ({}, {"a": "a"}):
            try:
                evaluator(("a", "b"), from_topology(("a", "b")), bad)
            except ValueError:
                continue
            raise AssertionError("An incomplete sampling map was accepted")


def wide_test():
    for k in (1, 2, 4, 8, 12):
        gene, topology = wide(k, 0)
        species = from_topology(topology)
        p, stats = scheduled(gene, species)
        assert p == probability(gene, species)[0] and 0 < p < 1
        if k <= 4:
            assert p == ordinary(gene, species)
        assert stats["max_state_volume"] == max(3 * k, 2**k)
        assert stats["max_region_branches"] == 1
        assert stats["max_product_rows"] <= (2 * k + 1) ** 2
        assert stats["max_table_volume"] == 1
    blocks = [wide(4, z) for z in range(2)]
    gene, topology = map(concatenate, zip(*blocks))
    species = from_topology(topology)
    p, stats = scheduled(gene, species, cut_volume=12)
    assert p == probability(gene, species)[0] and 0 < p < 1
    assert stats["max_region_branches"] == 1
    assert stats["max_table_volume"] == 12


def cli_test():
    root = Path(__file__).resolve().parents[1]
    for name, value in [("example.json", "1/6"), ("example-wide.json", "1187/1728000")]:
        for options in ([], ["--cut-volume", "1"]):
            command = [sys.executable, "-B", str(root / "algorithm.py"), str(root / name)]
            result = json.loads(subprocess.check_output(command + options))
            assert result["exact"] and result["probability"] == value
            if options and name == "example-wide.json":
                assert result["statistics"]["max_region_branches"] == 1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    cli_test()
    grid_test()
    topology_test()
    wide_test()
    print("PASS moments, signed rows, boundary cases, labelled histories and wide regions")
