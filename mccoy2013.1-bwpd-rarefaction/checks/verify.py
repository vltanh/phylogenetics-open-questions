#!/usr/bin/env python3
"""Exact finite-population BWPD expectation and exhaustive independent checks.

The combinatorial probability is exact (fractions.Fraction). For theta=0,1
and rational branch lengths the returned mean is exact as well. Other exponents
are evaluated with Python floating point; no exact-real numerical claim is made.
"""
from fractions import Fraction
from itertools import combinations
from math import comb, isclose


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def balance(m, k, theta):
    if k == 0 or k == m:
        return Fraction(0)
    if theta == 0:
        return Fraction(1)
    b = Fraction(2 * min(k, m - k), m)
    return b if theta == 1 else float(b) ** theta


def expected_bwpd(n, m, edges, theta):
    """edges is an iterable of (number of individuals below edge, edge length)."""
    if not 1 <= m <= n or theta < 0:
        raise ValueError("need 1 <= m <= n and theta >= 0")
    total = Fraction(0)
    denominator = comb(n, m)
    scores = [balance(m, k, theta) for k in range(m+1)]
    # Equal split abundances share exactly the same transform.
    lengths = {}
    for a, length in edges:
        if not 0 <= a <= n:
            raise ValueError("edge count outside population")
        a = min(a, n-a)
        lengths[a] = lengths.get(a, 0) + length
    for a, length in lengths.items():
        edge_mean = sum((Fraction(choose(a, k) * choose(n-a, m-k), denominator)
                         * scores[k]
                         for k in range(max(0, m-(n-a)), min(m, a)+1)), Fraction(0))
        total += length * edge_mean
    return total


def direct(n, m, edges, theta):
    vals = []
    for s in combinations(range(n), m):
        ss = set(s)
        vals.append(sum((length * balance(m, len(ss & a), theta)
                         for a, length in edges), Fraction(0)))
    return sum(vals, Fraction(0)) / len(vals)


def verify():
    checks = 0
    for n in range(1, 10):
        for m in range(1, n+1):
            samples = list(map(set, combinations(range(n), m)))
            for a in range(n+1):
                A = set(range(a))
                for k in range(m+1):
                    observed = sum(len(s & A) == k for s in samples)
                    assert observed == choose(a, k) * choose(n-a, m-k)
                    checks += 1
                for theta in (0, Fraction(1,4), Fraction(1,2), 1, 2):
                    exact = expected_bwpd(n, m, [(a, Fraction(3,2))], theta)
                    enumerated = direct(n, m, [(A, Fraction(3,2))], theta)
                    if theta in (0, 1):
                        assert exact == enumerated
                        if theta == 1:
                            original = Fraction(3,2) * balance(n,a,1)
                            assert (exact == original) == (2*min(a,n-a) <= m)
                    else:
                        assert isclose(exact, enumerated, rel_tol=2e-12, abs_tol=1e-12)
                    checks += 1
    # Simultaneous splits, arbitrary overlapping (hence stronger than tree-laminar) sets.
    n = 8
    edges = [(set(range(3)), Fraction(7,5)),
             ({1,2,5,7}, Fraction(11,9)),
             ({5,7}, Fraction(2,3))]
    for m in range(1,n+1):
        for theta in (0, Fraction(1,2), 1):
            f = expected_bwpd(n,m,[(len(a),l) for a,l in edges],theta)
            d = direct(n,m,edges,theta)
            assert isclose(f,d,rel_tol=2e-12,abs_tol=1e-12)
            checks += 1
    # A concrete exact example; this value is not a statistical estimate.
    example = expected_bwpd(8,4,[(3,Fraction(3,2)),(4,Fraction(2,3))],1)
    print(f"{checks} independent exhaustive checks passed; example mean = {example}")

if __name__ == "__main__":
    verify()
