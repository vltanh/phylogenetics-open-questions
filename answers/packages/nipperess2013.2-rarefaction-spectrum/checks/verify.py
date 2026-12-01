#!/usr/bin/env python3
"""Independent exact finite-subset and tree witnesses for the paper's claims."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb
from random import Random
from spectrum import (rooted_curve, recover_rooted, unrooted_curve,
                      recover_unrooted_tail, kernel_collision)

CHECKS = Counter()


def require(condition, category):
    assert condition, category
    CHECKS[category] += 1


def actual_means(n, cuts):
    """Directly enumerate actual selected mark sets; no probability formulas."""
    root = [Fraction(0)]*(n+1)
    unroot = [Fraction(0)]*(n+1)
    full = (1 << n)-1
    for chosen in range(1 << n):
        m = chosen.bit_count()
        for side, length in cuts:
            left = bool(chosen & side)
            right = bool(chosen & (full ^ side))
            if left:
                root[m] += length
            if left and right:
                unroot[m] += length
    return ([x/comb(n, m) for m, x in enumerate(root)],
            [x/comb(n, m) for m, x in enumerate(unroot)])


def spectra(n, cuts):
    r = [Fraction(0)]*n
    u = [Fraction(0)]*(n//2)
    for side, length in cuts:
        a = side.bit_count()
        if a:
            r[n-a] += length
        if 0 < a < n:
            u[min(a, n-a)-1] += length
    return r, u


def leaves(tree):
    return 1 if tree is None else leaves(tree[0])+leaves(tree[1])


def canonical(tree):
    if tree is None:
        return "*"
    return "("+",".join(sorted((canonical(tree[0]), canonical(tree[1]))))+")"


def cuts_of_tree(tree):
    """Assign unique leaf marks recursively; record the actual child-leaf sets."""
    cuts = []
    counter = 0
    def visit(t):
        nonlocal counter
        if t is None:
            result = 1 << counter
            counter += 1
            return result
        left, right = visit(t[0]), visit(t[1])
        cuts.extend([(left, Fraction(1)), (right, Fraction(1))])
        return left | right
    visit(tree)
    return counter, cuts


def main():
    rng = Random(201302)
    # Includes inactive snips, full distal sides, multiplicity models, and signed
    # lengths (the linear identities hold there as well).
    for n in range(1, 10):
        for _ in range(14):
            cuts = [(rng.randrange(1 << n), Fraction(rng.randrange(-3, 10), rng.randrange(1, 5)))
                    for _ in range(2*n+1)]
            root_actual, unroot_actual = actual_means(n, cuts)
            r, u = spectra(n, cuts)
            require(rooted_curve(n, r) == root_actual, "actual rooted subset means")
            require(unrooted_curve(n, u) == unroot_actual, "actual unrooted subset means")
            require(recover_rooted(root_actual) == r, "rooted decoder")
            h = n//2
            tail = {m: unroot_actual[m] for m in range(n-h+1, n+1)}
            require(recover_unrooted_tail(n, h, tail) == u, "unrooted tail decoder")

    # Arbitrary n, including substantially larger populations, without subset
    # enumeration. Tail-only dict deliberately prevents reading missing depths.
    for n in range(2, 61):
        for h in range(1, n//2+1):
            w = [Fraction(rng.randrange(1, 30), rng.randrange(1, 8)) for _ in range(h)]
            curve = unrooted_curve(n, w)
            tail = {m: curve[m] for m in range(n-h+1, n+1)}
            require(recover_unrooted_tail(n, h, tail) == w, "all support bounds")

    # Sharp lower bound: all fixed depth choices of size <h for small n,
    # plus an actual-sample interpretation of the resulting positive spectra.
    for n in range(2, 11):
        h = n//2
        for m in range(h):
            for depths in combinations(range(1, n+1), m):
                u, v = kernel_collision(n, h, depths)
                cu, cv = unrooted_curve(n, u), unrooted_curve(n, v)
                require(u != v and min(u+v)>0 and
                        all(cu[d] == cv[d] for d in depths), "positive collisions")
        u, v = kernel_collision(n, h, tuple(range(1, h)))
        path_u = [((1 << a)-1, length) for a, length in enumerate(u, 1)]
        path_v = [((1 << a)-1, length) for a, length in enumerate(v, 1)]
        _, exact_u = actual_means(n, path_u)
        _, exact_v = actual_means(n, path_v)
        require(exact_u == unrooted_curve(n, u) and exact_v == unrooted_curve(n, v),
                "actual marked-path realization")

    leaf = None
    cherry = (leaf, leaf)
    a = (cherry, cherry)
    b = ((cherry, leaf), leaf)
    t = ((leaf, a), b)
    s = ((leaf, b), a)
    n, ct = cuts_of_tree(t)
    ns, cs = cuts_of_tree(s)
    require(n == ns == 9 and canonical(t) != canonical(s), "nonisomorphic binary gadget")
    require(spectra(n, ct) == spectra(n, cs), "gadget spectra")
    require(actual_means(n, ct) == actual_means(n, cs), "512-subset gadget oracle")
    for extra in range(20):
        nt, ct = cuts_of_tree(t)
        ns, cs = cuts_of_tree(s)
        require(nt == ns == 9+extra and canonical(t) != canonical(s) and
                spectra(nt, ct) == spectra(ns, cs), "uniform growing shape family")
        t, s = (t, leaf), (s, leaf)

    # Computational scope only: this does not assert a formally proved minimum.
    shapes = {1: {"*": None}}
    for n in range(2, 10):
        bucket = {}
        for left_size in range(1, n):
            for left in shapes[left_size].values():
                for right in shapes[n-left_size].values():
                    tree = (left, right)
                    bucket[canonical(tree)] = tree
        shapes[n] = bucket
        groups = Counter(tuple(spectra(n, cuts_of_tree(tree)[1])[0])
                         for tree in bucket.values())
        collision_pairs = sum(c*(c-1)//2 for c in groups.values())
        require(collision_pairs == (1 if n == 9 else 0), "small-tree collision enumeration")
        print(f"n={n}: {len(bucket)} rooted shapes, {collision_pairs} colliding pairs")

    print("All exact checks passed.")
    for key, count in CHECKS.items():
        print(f"{key}: {count}")
    print("Total comparisons:", sum(CHECKS.values()))


if __name__ == "__main__":
    main()
