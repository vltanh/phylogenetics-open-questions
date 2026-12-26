"""Compare the profile algorithm to independent original-family enumeration."""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from random import Random
from time import perf_counter

from linked_dp import pattern_runs, solve, solve_uncompressed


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


def inspect_witness(taxa, columns, alpha, answer):
    actual, red, backbone, parents = answer
    alphabet = tuple(sorted({state for column in columns for state in column}))
    paths = [root_path(backbone, taxa + k) for k in range(2)]
    prefix = 0
    for a, b in zip(*paths):
        if a != b:
            break
        prefix += 1
    assert sum(map(len, paths)) - 2 * prefix >= 4
    displays = [prune(backbone, taxa, taxa + k, red) for k in range(2)]
    score = sum(min(sankoff(displays[k], column, alphabet)) for k, column in zip(parents, columns))
    score += alpha * sum(a != b for a, b in zip(parents, parents[1:]))
    assert len(parents) == len(columns) and actual == score, (actual, score, answer, columns)


def verify():
    rng = Random(20261203)
    comparisons = 0
    for taxa in (4, 5, 6, 7):
        trials = 40 if taxa <= 5 else 12 if taxa == 6 else 2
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
            answer = solve(taxa, columns, alpha)
            expected = oracle(taxa, columns, alpha)
            assert answer[0] == expected, (taxa, columns, alpha, answer, expected)
            inspect_witness(taxa, columns, alpha, answer)
            comparisons += 1
    print(f"{comparisons} global optima agree with original-family enumeration and witness rescoring")

    for taxa, multiplicity in ((6, 5), (7, 5), (7, 6), (8, 6), (8, 8)):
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
            inspect_witness(taxa, columns, alpha, reduced)
    print("20 duplicate-row cap instances agree with uncompressed DP and witness rescoring")

    first, second = ((0, 1), (2, 3)), ((0, 2), (1, 3))
    p, q = (0, 0, 1, 1), (0, 1, 0, 1)
    assert minimum_cost((p, q, p, q), (0, 1), first, second, Fraction(1, 4)) == Fraction(19, 4)
    assert minimum_cost((p, p, q, q), (0, 1), first, second, Fraction(1, 4)) == Fraction(17, 4)
    print("Quartet regression confirms separated repeats cannot be merged")

    for taxa in (7, 8, 80):
        if taxa < 80:
            patterns = ((0, 0, 0, 1, 1, 0, 1, 1), (0, 0, 1, 0, 1, 1, 0, 1))
        else:
            patterns = ((1, 0) + (0,) * 78, (0, 1) + (0,) * 78)
        columns = [tuple(x ^ (i % 2) for x in p[:taxa]) for p in patterns for i in range(12)]
        start = perf_counter()
        answer = solve(taxa, columns, 1)
        elapsed = perf_counter() - start
        inspect_witness(taxa, columns, 1, answer)
        print(f"{taxa} taxa, {len(columns)} columns -> {len(pattern_runs(columns)[0])} runs: "
              f"optimum {answer[0]} in {elapsed:.3f}s")


if __name__ == "__main__":
    verify()
