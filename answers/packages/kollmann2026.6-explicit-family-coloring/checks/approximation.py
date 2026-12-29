"""Check approximation and exact boundary states by direct reduction on small trees."""

from itertools import combinations, product
from random import Random

from verify import BinaryTree, all_trees, check_rows, direct_bound, mixed_pairs
from pairs import winner_vectors
from round_pairs import twice


def verify():
    rng = Random(812)
    for n in range(1, 7):
        labels = tuple(range(n))
        sets = list(combinations(labels, 2)) + [(x,) for x in labels]
        atoms = [(pair, mode) for pair in sets for mode in [False, True]]
        trees = all_trees(labels)
        for tree in (trees if n <= 4 else rng.sample(trees, 18)):
            opt = direct_bound(tree, atoms)
            it = BinaryTree(tree)
            modes = (product(range(3), repeat=len(sets)) if n <= 3 else
                     (rng.choices(range(3), k=len(sets)) for _ in range(32)))
            for code in modes:
                mask = sum(1 << (2*i + x - 1) for i, x in enumerate(code) if x)
                req = [p for j, p in enumerate(atoms) if mask & (1 << j)]
                k = opt(mask)
                lower, rows = twice(it, req)
                assert lower <= k <= len(rows) <= 2 * lower
                check_rows(tree, req, rows, 2 * lower)
                if k <= 4:
                    check_rows(tree, req, mixed_pairs(it, req, k), k)
                    if k:
                        assert mixed_pairs(it, req, k - 1) is None
                if n <= 4 and k <= 3:
                    check_rows(tree, req, winner_vectors(it, req, k), k)
                    if k:
                        assert winner_vectors(it, req, k - 1) is None
    print("Dual lower bounds, matching, boundary states and survival replay agree.")


if __name__ == "__main__":
    verify()
