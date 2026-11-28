"""Independent literal checks for the two positive reconstruction theorems."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import inf
from random import Random
from safety_radius import safety_radii
from two_candidate import merge_outcomes, reconstruct


@lru_cache(None)
def shapes(n):
    if n == 1:
        return (None,)
    return tuple((l, r) for i in range(1, n) for l in shapes(i) for r in shapes(n-i))


def weighted(shape, random):
    if shape is None:
        return None
    return tuple((random.randrange(9), weighted(s, random)) for s in shape)


def brute_radius(tree, r):
    # Enumerate every vertex coloring with the root fixed at state zero.
    # Compute each leaf mask from the tip colors without using the radius recurrence.
    def visits(node, color):
        if node is None:
            yield 1 << color, 0
            return

        def branch(edge):
            cost, child = edge
            for state in range(r):
                for mask, below in visits(child, state):
                    yield mask, below + cost * (state != color)

        for (a, cost_a), (b, cost_b) in product(branch(node[0]), branch(node[1])):
            yield (a & b) or (a | b), cost_a + cost_b

    bad = excluded = inf
    for mask, cost in visits(tree, 0):
        if mask != 1:
            bad = min(bad, cost)
        if not (mask & 1):
            excluded = min(excluded, cost)
    return bad, excluded


@lru_cache(None)
def subsets(r, size, enriched):
    return tuple(frozenset(s) for s in combinations(range(r), size) if not enriched or 0 in s)


def literal_kernel(r, i, h, j, g):
    left, right = subsets(r, i, h), subsets(r, j, g)
    masses = Counter()
    for a, b in product(left, right):
        outcomes = merge_outcomes(r, a, b)
        for s in outcomes:
            masses[len(s), 0 in s] += Q(1, len(outcomes) * len(left) * len(right))
    return masses


def overlap_prob(r, i, j, k):
    from math import comb
    return Q(comb(i,k)*comb(r-i,j-k),comb(r,j)) if 0 <= j-k <= r-i else Q(0)


def folded_kernel(r, i, h, j, g):
    """Compute the four masses independently from the overlap probabilities."""
    if not h and g:
        return folded_kernel(r, j, g, i, h)
    masses = Counter()
    for k in range(min(i, j)+1):
        if h and g:
            weight = overlap_prob(r-1, i-1, j-1, k-1) if k else Q(0)
        else:
            weight = overlap_prob(r, i, j, k)
        if not weight:
            continue
        size = k if k else 2
        if not h:
            inclusion = Q(size,r)
        elif g:
            inclusion = Q(1)
        elif r == 3 and k == 0 and i+j == 3:
            inclusion = Q(2,3)
        else:
            inclusion = Q(k if k else 1, i)
        masses[size, True] += weight*inclusion
        masses[size, False] += weight*(1-inclusion)
    return masses


def checks():
    random = Random(451)
    assert reconstruct(((1, 1), (1, 2)), 20, random) == 1
    radius_checks = 0
    for n in range(2,6):
        for shape in shapes(n):
            for _ in range(2):
                tree = weighted(shape, random)
                for r in (2,3):
                    assert safety_radii(tree) == brute_radius(tree,r)
                    radius_checks += 1
    print(f"{radius_checks} exact radius comparisons against exhaustive vertex colorings")

    kernel_checks = 0
    for r in range(2, 11):
        for i,h,j,g in product((1,2), (False,True), (1,2), (False,True)):
            masses = literal_kernel(r,i,h,j,g)
            assert masses == folded_kernel(r,i,h,j,g)
            output = sum(masses[size, True] / size for size in (1,2))
            mean_input = (Q(1,i if h else r) + Q(1,j if g else r)) / 2
            assert output >= mean_input and sum(masses.values()) == 1
            for size in (1,2):
                total = masses[size, True] + masses[size, False]
                assert r*masses[size, True] >= size*total
            kernel_checks += 1
    print(f"{kernel_checks} labeled-set kernels agree with the folded two-candidate calculation")


def check_marginal_lp():
    import numpy as np
    from scipy.optimize import linprog
    from marginal_risk import worst_failure

    def patterns(tree, r, color):
        if tree is None:
            yield 1 << color, ()
            return

        def branch(edge):
            _, child = edge
            for state in range(r):
                for mask, changes in patterns(child, r, state):
                    yield mask, (int(state != color),) + changes

        for (a, left), (b, right) in product(branch(tree[0]), branch(tree[1])):
            yield (a & b) or (a | b), left + right

    def preorder(tree):
        if tree is not None:
            for p, child in tree:
                yield p
                yield from preorder(child)

    rng = Random(132)
    checks = 0
    for n in range(2, 5):
        for shape in shapes(n):
            def rates(s):
                return None if s is None else tuple((rng.randrange(6)/5, rates(c)) for c in s)
            for _ in range(3):
                tree = rates(shape)
                for exclusion in (False, True):
                    dual = worst_failure(tree, exclusion=exclusion)
                    for r in (2, 3):
                        failures = {changes for mask, changes in patterns(tree,r,0)
                                    if (not (mask & 1) if exclusion else mask != 1)}
                        columns = np.array([(*c, 1) for c in failures], dtype=float).T
                        primal = linprog(-np.ones(len(failures)), A_ub=columns,
                                         b_ub=[*preorder(tree), 1], method="highs")
                        assert primal.success and abs(dual + primal.fun) < 1e-9
                        checks += 1
    print(f"{checks} numerical LP comparisons against the full failing-history primal")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lp", action="store_true", help="also verify the optional SciPy solver")
    args = parser.parse_args()
    checks()
    if args.lp:
        check_marginal_lp()
