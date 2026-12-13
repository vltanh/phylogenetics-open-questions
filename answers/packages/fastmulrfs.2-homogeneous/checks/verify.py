#!/usr/bin/env python3
"""Exact ranked-tree counts and arithmetic bounds for the critical process."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial


def histories(clades, merges=frozenset()):
    if len(clades) == 1:
        yield merges
        return
    for i, j in combinations(range(len(clades)), 2):
        combined = clades[i] | clades[j]
        others = tuple(part for k, part in enumerate(clades) if k not in (i, j))
        yield from histories(others + (combined,), merges | {combined})


def check_ranked_counts():
    taxa = tuple(frozenset(x) for x in "abcdef")
    ingroup = frozenset("abcdef")
    scores = Counter()
    for clades in histories(taxa):
        scores["total"] += 1
        for state, name in (("cd", "rival"), ("def", "true")):
            state = frozenset(state)
            if state in clades or ingroup - state in clades:
                scores[f"unrooted_{name}"] += 1
            if state in clades:
                scores[f"appended_{name}"] += 1
        for sides, name in (
            (("ef", "def", "cdef", "bcdef", "abcdef"), "true"),
            (("ef", "cd", "cdef", "bcdef", "abcdef"), "rival"),
        ):
            if clades == frozenset(frozenset(s) for s in sides):
                scores[f"complete_{name}"] += 1
    assert dict(scores) == {
        "total": 2700,
        "unrooted_rival": 396,
        "unrooted_true": 216,
        "appended_rival": 360,
        "appended_true": 135,
        "complete_true": 1,
        "complete_rival": 2,
    }
    distinct = Q(factorial(6), 6**6)
    total = scores["total"]
    assert distinct * Q(scores["unrooted_rival"] - scores["unrooted_true"], total) == Q(1, 972)
    assert distinct * Q(scores["appended_rival"] - scores["appended_true"], total) == Q(5, 3888)
    return total


def check_cut_restrictions():
    universe = frozenset("abcdefg")
    true = tuple(frozenset(s) for s in ("ef", "def", "cdef", "bcdef"))
    rival = tuple(frozenset(s) for s in ("ef", "cd", "cdef", "bcdef"))

    def splits(tree, present):
        return {
            frozenset((side & present, present - side))
            for side in tree
            if len(side & present) > 1 and len(present - side) > 1
        }

    checked = 0
    for n in range(1, 8):
        for species in combinations(sorted(universe), n):
            present = frozenset(species)
            before, after = splits(true, present), splits(rival, present)
            assert len(before) == len(after) == max(0, n - 3)
            assert len(before - after) <= 1 and len(after - before) <= 1
            if n <= 5:
                assert all(min(map(len, s)) == 2 for s in before | after)
            checked += 1
    outgroup = frozenset("ghij")
    additions = (outgroup, frozenset("gh"), frozenset("ij"))
    expanded_true = true + additions
    expanded_rival = rival + additions
    for n in range(1, 11):
        for species in combinations("abcdefghij", n):
            present = frozenset(species)
            before = splits(expanded_true, present)
            after = splits(expanded_rival, present)
            assert len(before - after) <= 1 and len(after - before) <= 1
            if len(present - outgroup) <= 2:
                assert before == after
            checked += 1
    return checked


def check_coverage_constants():
    # Partitions of six assigned values by their progenitor are enough to
    # check the combinatorial union bound for several small ancestor counts.
    def assign(n):
        return sum(len(set(f)) < 6 for f in product(range(n), repeat=6))

    for n in range(1, 8):
        assert assign(n) <= comb(6, 2) * n**5
    assert Q(6 * 5 * 4 * 3, 6**4) == Q(5, 18)


def check_bounds(c):
    l = c**5
    t = c**6
    eta = c**-20
    s = 1 / (1 + t)
    g = 1 / (1 + l + t)
    u = 6 * s * (1 - s)**5
    tau = u / (1 + l*u)
    z = l*u / (1 + l*u)
    e0 = 22 * eta
    fifth_moment = 1 + 30*l + 150*l**2 + 240*l**3 + 120*l**4

    assert 5*c**-6 <= u <= 6*c**-6
    assert 4*c**-6 <= tau <= 6*c**-6
    assert 4/c <= z <= 6/c
    assert (1-z)/972-z > Q(1, 3000)
    assert fifth_moment <= 541*l**4

    # Verify the thinned generating function over representative rationals.
    for point in (Q(0), Q(1, 3), Q(7, 11), Q(1)):
        q = 1-u+u*point
        assert 1-(1-q)/(1+l*(1-q)) == 1-tau+tau*(1-z)*point/(1-z*point)

    ungated = tau*z**5*((1-z)/972-z) - 2*(e0+15*s**2+g*tau*z**2)
    complete = tau*z**5*(Q(5, 3888)*(1-z)-z) - 2*(e0+15*s**6*fifth_moment)
    assert ungated > c**-11 and complete > c**-11

    h = 1 / (1 + l + t - 2*eta)
    assert c**-6/3 <= h <= 2*c**-6
    expanded = tau*z**5*((1-z)/972-z) - 2*(e0+15*s**2+2*c**-6*tau*z**2)
    adverse = 12*eta + e0 + 15*s**2 + tau*z**3 + h*tau*z**2
    accepted = h - 12*eta
    assert expanded > c**-11
    assert adverse <= 1300*c**-9 and accepted >= c**-6/4
    assert adverse / accepted <= 5200*c**-3



if __name__ == "__main__":
    print(f"Checked {check_ranked_counts():,} ranked histories and {check_cut_restrictions()} restrictions.")
    check_coverage_constants()
    for c in (Q(10_000), Q(100_001, 10), Q(20_000), Q(10**6)):
        check_bounds(c)
    print("Exact critical thinning and both bias bounds passed.")
