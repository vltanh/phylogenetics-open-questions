"""Exercise exact subset search, polynomial search and block lookup against small oracles."""

import argparse
import json
import os
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from random import Random

from linked_dp import pattern_runs, representatives, solve, solve_uncompressed

HERE = Path(__file__).resolve().parent


def build(directory):
    binary = Path(directory) / "linked_search"
    run([os.environ.get("CXX", "g++"), "-std=c++20", "-O3", "-Wall", "-Wextra",
         "-Wpedantic", "-Werror", str(HERE / "linked_search.cpp"), "-o", str(binary)],
        check=True)
    return binary


def temporary():
    folder = Path(os.environ.get("TMPDIR", Path.home() / ".local/state/agent-scratch/linked-pattern"))
    folder.mkdir(exist_ok=True, parents=True)
    return TemporaryDirectory(dir=folder)


def invoke(binary, n, columns, alpha, *flags):
    header = f"{n} {len(columns)} {alpha.numerator} {alpha.denominator}\n"
    rows = "".join(" ".join(map(str, row)) + "\n" for row in zip(*columns))
    result = run([str(binary), *map(str, flags)], input=header + rows,
                 text=True, capture_output=True, check=False)
    assert result.returncode == 0, result.stderr
    return json.loads(result.stdout)


def decoded(result):
    def convert(t):
        return t if isinstance(t, int) else tuple(map(convert, t))
    return (Fraction(result["value"], result["den"]), convert(result["red"]),
            convert(result["blue"]), tuple(map(int, result["history"])))


@lru_cache(maxsize=None)
def trees(leaves):
    if len(leaves) == 1:
        return leaves
    result = []
    for size in range(len(leaves) - 1):
        for others in combinations(leaves[1:], size):
            left = (leaves[0], *others)
            right = tuple(leaf for leaf in leaves if leaf not in left)
            result.extend(product(trees(left), trees(right)))
    return tuple(result)


def edges(tree):
    """Each path enters an edge below the virtual outgroup root."""
    yield ()
    if isinstance(tree, tuple):
        for side, child in enumerate(tree):
            yield from ((side, *path) for path in edges(child))


def attach(tree, path, branch):
    if not path:
        return tree, branch
    side, *remaining = path
    children = list(tree)
    children[side] = attach(children[side], remaining, branch)
    return tuple(children)


@lru_cache(maxsize=40000)
def sankoff(tree, column, alphabet):
    if isinstance(tree, int):
        return tuple(0 if a == column[tree] else float("inf") for a in alphabet)
    left, right = (sankoff(child, column, alphabet) for child in tree)
    return tuple(sum(min(cost + (parent != child) for cost, child in zip(row, alphabet))
                     for row in (left, right)) for parent in alphabet)


def minimum_cost(columns, alphabet, first, second, alpha):
    costs = (0, 0)
    for column in columns:
        costs = tuple(min(costs[k], costs[1 - k] + alpha)
                      + min(sankoff(tree, column, alphabet))
                      for k, tree in enumerate((first, second)))
    return min(costs)


def oracle(taxa, columns, alpha):
    alphabet = tuple(sorted({state for column in columns for state in column}))
    best = float("inf")
    for size in range(1, taxa - 2):
        for red in combinations(range(taxa), size):
            outgroup, *blue = (a for a in range(taxa) if a not in red)
            for red_tree, blue_tree in product(trees(red), trees(tuple(blue))):
                displays = [(outgroup, attach(blue_tree, path, red_tree)) for path in edges(blue_tree)]
                for first, second in combinations(displays, 2):
                    best = min(best, minimum_cost(columns, alphabet, first, second, alpha))
    return best


def prune(tree, taxa, active, red):
    if isinstance(tree, int):
        return red if tree == active else tree if tree < taxa else None
    children = [item for child in tree if (item := prune(child, taxa, active, red)) is not None]
    return tuple(children) if len(children) == 2 else children[0] if children else None


def root_path(tree, target):
    if isinstance(tree, int):
        return () if tree == target else None
    for side, child in enumerate(tree):
        path = root_path(child, target)
        if path is not None:
            return side, *path
    return None



def leaves(tree):
    if isinstance(tree, int):
        return [tree]
    assert len(tree) == 2
    return leaves(tree[0]) + leaves(tree[1])


def valid_displays(taxa, answer, length):
    _, red, backbone, parents = answer
    assert len(parents) == length and set(parents) <= {0, 1}
    assert sorted(leaves(red) + leaves(backbone)) == list(range(taxa + 2))
    assert len(leaves(backbone)) >= 5
    paths = [root_path(backbone, taxa + k) for k in range(2)]
    assert all(paths) and paths[0][0] == paths[1][0]
    prefix = 0
    for a, b in zip(*paths):
        if a != b:
            break
        prefix += 1
    assert sum(map(len, paths)) - 2 * prefix >= 4
    displays = [prune(backbone, taxa, taxa + k, red) for k in range(2)]
    assert all(sorted(leaves(tree)) == list(range(taxa)) for tree in displays)
    return displays


def inspect_witness(taxa, columns, alpha, answer):
    actual, _, _, parents = answer
    alphabet = tuple(sorted({state for column in columns for state in column}))
    displays = valid_displays(taxa, answer, len(columns))
    score = sum(min(sankoff(displays[k], column, alphabet)) for k, column in zip(parents, columns))
    score += alpha * sum(a != b for a, b in zip(parents, parents[1:]))
    assert actual == score == minimum_cost(columns, alphabet, *displays, alpha)


def kruskal(taxa, columns):
    components = list(range(taxa))
    cost = 0
    edges = [(sum(c[x] != c[y] for c in columns), x, y)
             for x, y in combinations(range(taxa), 2)]
    for d, x, y in sorted(edges):
        a, b = components[x], components[y]
        if a != b:
            cost += d
            components = [b if z == a else z for z in components]
    return cost


def heuristic(binary, taxa, columns, alpha, *flags):
    result = invoke(binary, taxa, columns, alpha, *flags)
    answer = decoded(result)
    inspect_witness(taxa, columns, alpha, answer)
    assert result["mst"] == kruskal(taxa, columns)
    assert answer[0] <= result["seed"] <= result["mst"]
    m = max(4, len(set(zip(*columns)))) if "--collapse" in flags else taxa
    assert result["retained"] == m
    assert m * result["mst"] <= 2 * (m-1) * answer[0]
    return answer[0], result["mst"]


def exact_case(taxa, columns, alpha, binary=None):
    expected = oracle(taxa, columns, alpha)
    answer = solve(taxa, columns, alpha)
    assert answer[0] == expected, (taxa, columns, alpha, answer, expected)
    inspect_witness(taxa, columns, alpha, answer)
    if binary:
        seed, d = heuristic(binary, taxa, columns, alpha)
        wide, _ = heuristic(binary, taxa, columns, alpha, "--all-pairs", "--width", 5)
        compact, d0 = heuristic(binary, taxa, columns, alpha, "--collapse")
        m = max(4, len(set(zip(*columns))))
        assert expected <= compact and m * d0 <= 2 * (m-1) * expected
        assert expected <= wide <= seed and taxa * d <= 2 * (taxa-1) * expected
    return expected


def verify(binary):
    rng = Random(20261203)
    binary_patterns = [(0, *p) for p in product(range(2), repeat=3)]
    for columns in product(binary_patterns, repeat=3):
        for alpha in (0, Fraction(1, 4), Fraction(3, 2)):
            exact_case(4, columns, alpha)
    print("Binary quartet histories agree with explicit search and independent rescoring")

    for taxa in (4, 5, 6, 7):
        trials = 40 if taxa <= 5 else 12 if taxa == 6 else 3
        for trial in range(trials):
            alphabet = tuple(range(2 + trial % 2))
            alpha = (0, Fraction(1, 2), 1, 4)[trial % 4]
            columns = []
            for _ in range(trial % 4):
                pattern = tuple(rng.choice(alphabet) for _ in range(taxa))
                for _ in range(3):
                    labels = rng.sample(alphabet, len(alphabet))
                    columns.append(tuple(labels[x] for x in pattern))
                    if rng.random() < 0.4:
                        columns.append((rng.choice(alphabet),) * taxa)
            if trial % 3 == 0:
                columns.append((0,) * taxa)
            exact_case(taxa, columns, alpha, binary)
    print("Heterogeneous, renamed and constant patterns agree with the topology oracle")
    print("Prim bounds, heuristic witnesses and exact objective ratios hold")

    for taxa, multiplicity in ((6, 2), (6, 5), (7, 5), (7, 6), (8, 6), (8, 8)):
        for trial in range(4):
            types = [0] * multiplicity + list(range(1, taxa - multiplicity + 1))
            rng.shuffle(types)
            columns = []
            for _ in range(trial):
                code = tuple(rng.randrange(3) for _ in range(1 + taxa - multiplicity))
                columns.append(tuple(code[t] for t in types))
            alpha = Fraction(trial, 2)
            reduced = solve(taxa, columns, alpha)
            uncompressed = solve_uncompressed(taxa, columns, alpha)
            assert reduced[0] == uncompressed[0]
            keep, _ = representatives(taxa, columns)
            assert len(keep) == max(4, len(set(zip(*columns))))
            inspect_witness(taxa, columns, alpha, reduced)
            w, d = heuristic(binary, taxa, columns, alpha, "--collapse", "--all-pairs")
            m = len(keep)
            assert reduced[0] <= w <= d and m * d <= 2 * (m-1) * reduced[0]
    print("Row reduction agrees with the full table, including the padding cases")

    for taxa in (4, 5, 6):
        units = [tuple(int(i == j) for i in range(taxa)) for j in range(taxa)]
        assert exact_case(taxa, units, Fraction(2, 5), binary) == taxa
        assert kruskal(taxa, units) == 2 * (taxa - 1)
    print("Unit-vector matrices attain the spanning-tree lower certificate")

    columns = [tuple(int(i % 3 == j % 3) for i in range(1024)) for j in range(18)]
    restored = solve(1024, columns, 1)
    assert restored[0] == len(columns)
    inspect_witness(1024, columns, 1, restored)
    big = invoke(binary, 1024, columns, 1, "--collapse")
    assert big["retained"] == 4 and decoded(big)[0] == len(columns)
    inspect_witness(1024, columns, 1, decoded(big))
    print("Cherry expansion restores every label in the large duplicate-row fixture")

    p, q = (0, 0, 1, 1), (0, 1, 0, 1)
    assert exact_case(4, (p, q, p, q), Fraction(1, 4), binary) == Fraction(19, 4)
    assert exact_case(4, (p, p, q, q), Fraction(1, 4), binary) == Fraction(17, 4)
    alternating = (p, q) * 500
    assert len(pattern_runs(alternating)[0]) == 1000
    assert exact_case(4, alternating, Fraction(1, 4), binary) == Fraction(4999, 4)
    assert heuristic(binary, 4, alternating, Fraction(1, 4))[0] == Fraction(4999, 4)
    print("Nonconsecutive repeats retain their order across long alternating inputs")

    for width in range(1, 11):
        for length in (0, 1, width, 2 * width + 1, 63, 64, 65, 128, 131):
            taxa = 7
            q = rng.choice((1, 2, 4, 12, 64))
            columns = [tuple(rng.randrange(q) for _ in range(taxa)) for _ in range(length)]
            alpha = rng.choice((0, Fraction(1, 3), Fraction(8, 5), 100))
            result = invoke(binary, taxa, columns, alpha, "--width", width, "--bench", 1)
            assert result["pairs"] == 36
            value, _ = heuristic(binary, taxa, columns, alpha,
                                 "--width", width, "--cuts", 1, "--all-pairs")
            assert value == Fraction(result["value"], alpha.denominator)
    print("Blocked and direct scans agree at word and block boundaries, including padding")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path)
    options = parser.parse_args()
    with temporary() as folder:
        verify(options.binary.resolve() if options.binary else build(folder))
