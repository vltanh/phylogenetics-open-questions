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
    main4 = (1-g)*tau*(1-z)*z**3*Q(5, 18)
    main6 = tau*(1-z)*z**5*Q(5, 324)
    assert e0+15*s*s+tau*z**4+g*tau*z**2 <= 31*main4/c
    assert e0+15*s**6*fifth_moment+tau*z**6 <= 433*main6/c


def check_five():
    taxa = tuple(frozenset(x) for x in "abcd")
    trees = list(histories(taxa))
    hits = lambda side: sum(frozenset(side) in clades for clades in trees)
    assert len(trees) == 18 and hits("ab") == 4 and hits("bcd") == 3
    assert sum(frozenset("cd") in t and frozenset("ab") in t for t in trees) == 2
    assert sum(frozenset("cd") in t and frozenset("bcd") in t for t in trees) == 1
    assert Q(factorial(4), 4**4)*Q(hits("ab")-hits("bcd"), len(trees)) == Q(1, 192)

    def project(tree, r):
        return {frozenset((r & a, r-a)) for a in map(frozenset, tree)
                if min(len(r & a), len(r-a)) >= 2}

    for out in ("g", "ghij"):
        common = ["cd", out, "gh", "ij"] if out == "ghij" else ["cd"]
        for k in range(len(out)+5):
            for labels in combinations("abcd"+out, k):
                r = frozenset(labels)
                truth = project(common+["bcd"], r)
                rival = project(common+["ab"], r)
                assert len(truth) == len(rival) == max(0, k-3)
                assert len(truth-rival) <= 1
                if not r.intersection(out) or len(r.difference(out)) < 3:
                    assert truth == rival


def check_five_bounds(c):
    s, eta = 1/(1+c**6), c**-20
    u = 4*s*(1-s)**3
    tau = u/(1+c**5*u)
    z = c**5*tau
    assert 3*c**-6 <= tau <= 4*c**-6 and 3/c <= z <= 4/c
    assert tau*z**3*((1-z)/192-z)-2*(9*eta+6*s*s) > 1/(20*c**9)
    h = 1/(1+c**5+c**6-2*eta)
    adverse = 21*eta+6*s*s+tau*z**3+h*tau*z**2
    assert adverse <= 300*c**-9 and adverse/(h-12*eta) <= 1200*c**-3


def check_positions():
    # Endpoint i carries A, j carries B, and a fixed subset carries C.
    for n in range(1, 6):
        hists = tuple(histories(tuple(frozenset([i]) for i in range(n))))
        for k in range(1, n+1):
            c = frozenset(range(k))
            delta = 0
            for h in hists:
                clades = h | {frozenset([i]) for i in range(n)}
                for i, j in product(range(n), repeat=2):
                    active = c | {i,j}
                    sampled = {part & active for part in clades}
                    ab = i not in c and j not in c and {i, j} in sampled
                    bc = (i not in c and i != j and c | {j} in sampled)
                    bc |= k == 1 and i == j and i in c
                    delta += int(ab) - int(bc)
            d = n-k
            expected = d * (1 - Q(2, k+1) + (d-1) *
                            (Q(2, 3*(k+1)) - Q(2, (k+1)*(k+2)))) - int(k == 1)
            assert Q(delta, len(hists)) == expected, (n,k,delta,expected)
    p, eta = Q(1, 10**4), Q(1, 10**12)
    coefficient = (Q(1, 2) - Q(1, 18) - Q(2, 27)) / 3 - Q(1, 18)
    assert coefficient == Q(11, 162)
    assert p*p*(coefficient - 127*p) - 4*eta > Q(5, 10**10)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_ranked_counts()
    check_cut_restrictions()
    check_coverage_constants()
    check_positions()
    check_five()
    for c in (Q(10_000), Q(100_001, 10), Q(20_000), Q(10**6)):
        check_bounds(c)
        check_five_bounds(c)
    print("Ranked histories, restricted splits, quartet placements and drift bounds passed.")
