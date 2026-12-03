"""Exact finite certificates for the RF score and refinement calculations."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import comb, prod


@lru_cache(None)
def rooted_trees(leaves):
    if leaves & (leaves-1) == 0:
        return (leaves.bit_length()-1,)
    result = []
    anchor = leaves & -leaves
    left = (leaves-1) & leaves
    while left:
        if left & anchor:
            result.extend((a, b) for a in rooted_trees(left) for b in rooted_trees(leaves ^ left))
        left = (left-1) & leaves
    return tuple(result)


def clusters(tree):
    if isinstance(tree, int):
        return 1 << tree, ()
    a, children_a = clusters(tree[0])
    b, children_b = clusters(tree[1])
    return a | b, children_a + children_b + (a | b,)


@lru_cache(None)
def fitch(tree, character):
    if isinstance(tree, int):
        return 1 << ((character >> tree) & 1), 0
    a, x = fitch(tree[0], character)
    b, y = fitch(tree[1], character)
    if a & b:
        return a & b, x+y
    return a | b, x+y+1


def double_factorial(n):
    return prod(range(n, 0, -2))


def refinement_count(n, splits):
    extended = tuple(splits) + tuple(1 << i for i in range(n-1)) + ((1 << (n-1))-1,)
    if any(a & b not in (0, a, b) for a, b in combinations(extended, 2)):
        return 0
    local_factors = []
    for vertex in extended:
        children = [a for a in extended if a != vertex and a & vertex == a
                    and not any(b != a and b != vertex and a & b == a and b & vertex == b
                                for b in extended)]
        if children:
            local_factors.append(double_factorial(2*(len(children)+1)-5))
    return prod(local_factors)


def verify(n, truth, expected_minima, expected_at_one, expected_normalizer, worst=None):
    trees = {frozenset(clusters(r)[1][:-1]): (r, n-1)
             for r in rooted_trees((1 << (n-1))-1)}
    assert len(trees) == double_factorial(2*n-5)
    assert all(len(s) == n-3 for s in trees)
    chars = sorted(set().union(*trees))
    counts = Counter(len(s & truth) for s in trees)
    assert tuple(counts[i] for i in range(n-2)) == expected_normalizer
    true_loss = {s: sum(fitch(trees[truth], c)[1] for c in s) for s in trees}
    if n == 6:
        assert sum(true_loss.values()) == (627 if worst else 621)

    shifted_differences = []
    for rival, rt in trees.items():
        if rival == truth:
            continue
        gaps = {s: sum(fitch(rt, c)[1] for c in s)-true_loss[s] for s in trees}
        coeffs = tuple(sum(g for s,g in gaps.items() if len(s & truth) == j) for j in range(n-2))
        if rival == worst:
            assert coeffs == (-10, 0, 3, 1)
            assert tuple(sum(g*g for s,g in gaps.items() if len(s & truth) == j)
                         for j in range(n-2)) == (10, 8, 5, 1)
            assert gaps[truth] == 1 and gaps[worst] == -1
            continue
        if worst:
            coeffs = tuple(a-b for a,b in zip(coeffs, (-10, 0, 3, 1)))
        shifted_differences.append(tuple(sum(comb(j,k)*coeffs[j] for j in range(k,n-2))
                                         for k in range(n-2)))
    assert len(shifted_differences) == len(trees)-1-int(worst is not None)
    assert tuple(map(min, zip(*shifted_differences))) == expected_minima
    assert min(map(sum, shifted_differences)) == expected_at_one

    subsets = [frozenset(b) for k in range(n-2) for b in combinations(sorted(truth), k)]
    for requested in [frozenset()] + [frozenset(t) for t in combinations_with_replacement(chars, 2)]:
        by_tree = tuple(sum(comb(len(s & truth), j) for s in trees if requested <= s)
                        for j in range(n-2))
        by_refinement = tuple(sum(refinement_count(n, b | requested) for b in subsets if len(b) == j)
                              for j in range(n-2))
        assert by_tree == by_refinement, (n, truth, requested)
    print(f"{n} taxa, truth {sorted(truth)}: {len(shifted_differences)} coefficient tests, "
          "normalizer and refinement moments verified")


def main():
    verify(4, frozenset({5}), (0, 1), 1, (2, 1))
    verify(5, frozenset({9, 13}), (0, 3, 1), 4, (10, 4, 1))
    verify(6, frozenset({12, 17, 29}), (0, 15, 6, 1), 28, (68, 30, 6, 1))
    verify(6, frozenset({17, 25, 29}), (0, 0, 0, 0), 6, (74, 24, 6, 1), frozenset({12, 17, 29}))
    lower, upper = Fraction(149203, 100000), Fraction(149204, 100000)
    assert lower**3 + 3*lower**2 - 10 < 0 < upper**3 + 3*upper**2 - 10
    print("The unique threshold root is between 1.49203 and 1.49204")


if __name__ == "__main__":
    main()
