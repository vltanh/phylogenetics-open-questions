"""Enumerate guides and compare their clades with the score-induced merges."""

from functools import cache
from itertools import permutations
from random import Random

from mafft_poa import guide_edges


@cache
def shapes(n):
    if n == 1:
        return (None,)
    return tuple((left, right) for left_count in range(1, n)
                 for left in shapes(left_count) for right in shapes(n - left_count))


def label(tree, leaves):
    if tree is None:
        return next(leaves)
    return tuple(label(child, leaves) for child in tree)


def newick(tree):
    if isinstance(tree, int):
        return f"{tree}_q{tree}:0.1"
    return "(" + ",".join(map(newick, tree)) + "):2e-2"


def reference(tree, clades):
    if isinstance(tree, int):
        return frozenset((tree,))
    left, right = (reference(child, clades) for child in tree)
    clade = left | right
    clades.append(clade)
    return clade


def simulated_poa(n, edges, dense):
    roots = {i: i for i in range(1, n + 1)}
    clusters = {i: {i} for i in roots}
    ranked = [(len(edges) - t, a, b) for t, (a, b) in enumerate(edges)]
    if dense:
        ranked += [(0, a, b) for a in roots for b in range(1, a)]
    ranked += [(-1, a, a - 1) for a in range(2, n + 1)]
    clades = []
    for _, a, b in sorted(ranked, key=lambda edge: (-edge[0], max(edge[1:]), min(edge[1:]))):
        x, y = sorted((roots[a], roots[b]))
        if x == y:
            continue
        for member in clusters[y]:
            roots[member] = x
        clusters[x].update(clusters.pop(y))
        clades.append(frozenset(clusters[x]))
    return clades


def verify_tree(n, tree):
    edges = guide_edges(newick(tree) + ";", n)
    assert len(edges) == n - 1
    expected = []
    reference(tree, expected)
    assert simulated_poa(n, edges, dense=False) == expected
    assert simulated_poa(n, edges, dense=True) == expected


def run():
    count = 0
    for n in range(1, 7):
        for shape in shapes(n):
            for order in permutations(range(1, n + 1)):
                verify_tree(n, label(shape, iter(order)))
                count += 1
    rng = Random(9512)
    for _ in range(100):
        n = rng.randrange(7, 60)
        forest = list(range(1, n + 1))
        while len(forest) > 1:
            a = forest.pop(rng.randrange(len(forest)))
            b = forest.pop(rng.randrange(len(forest)))
            forest.append((a, b))
        verify_tree(n, forest[0])
        count += 1
    for text in (
        "(1,1);", "(1,2,3);", "(1,2)", "(1,2);;", "(1_x,2);", "((1),2);",
        "(1:0.1:0.2,2);", "(:0.1 1,2);", "(1:,2);", "(1,2);:0.1",
    ):
        try:
            guide_edges(text, 2)
        except ValueError:
            pass
        else:
            raise AssertionError(f"Accepted malformed guide {text!r}")
    assert guide_edges("(1: -1e-3,2):0.0;", 2) == [(1, 2)]
    deep = "(" * 1999 + "1" + "".join(f",{i})" for i in range(2, 2001)) + ";"
    assert len(guide_edges(deep, 2000)) == 1999
    print(f"{count:,} guides checked against both sparse and dense merge schedules")


if __name__ == "__main__":
    run()
