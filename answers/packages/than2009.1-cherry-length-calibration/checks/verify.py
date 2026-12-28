#!/usr/bin/env python3
"""Independent exact checks; no Lean execution."""
from fractions import Fraction as F
from itertools import product
from math import comb
from calibrate import binomial_tail, clopper_pearson, calibrate


def root_by_histories(m):
    # First event among every unordered pair of m+2 labelled lineages.
    if m == 1:
        return F(1, 3)
    return (1 + comb(m, 2) * root_by_histories(m-1)) / comb(m+2, 2)


def main():
    counts = {}
    for m in range(1, 101):
        assert root_by_histories(m) == F(2, 3*(m+1))
    counts['independent_root_recursions'] = 100
    kernels = 0
    for m in range(2, 17):
        for k in range(1, m+1):
            rate = comb(k+2, 2)
            v, prev = F(2, 3*(m+1)), F(2, 3*m)
            drift = 1 + comb(k, 2)*(prev-v) - (1+2*k)*v
            assert drift == F((m-k)*(3*m-k+1), 3*m*(m+1)) >= 0
            for scale, remote, mix, waitmix in product(range(5), repeat=4):
                a = F(scale, 8*rate)
                b = F(remote, 8)
                w = 1 - a*rate - b
                if w < 0:
                    continue
                pm = prev + F(mix,4)*(F(1,3)-prev)
                pw = v + F(waitmix,4)*(F(1,3)-v)
                p = a + (a*comb(k,2)+b)*pm+w*pw
                assert v <= p <= F(1,3)
                kernels += 1
    counts['exact_competitive_kernels'] = kernels
    intervals = 0
    for m, a, b in product(range(1,51), range(1,21), range(21)):
        x, z = F(a,20), F(b,20)
        p = (1-z)*F(1,3)+z*F(2,3*(m+1))
        mu = x*(1-p)
        qhi = 1-F(2,3*(m+1))
        assert mu/qhi <= x <= 3*mu/2
        ans = calibrate(m+2,mu,mu)
        assert ans['finite_length_compatible']
        intervals += 1
    counts['staggered_inversions'] = intervals
    mu1 = F(3,4)*(F(2,3)+F(1,2)/9)
    mu2 = F(13,18)*(F(2,3)+F(3,4)/9)
    assert mu1 == mu2 == F(13,24)
    strings = 0
    for n in range(11):
        for bs in product((0,1), repeat=n):
            r=sum(bs)
            assert mu1**r*(1-mu1)**(n-r) == mu2**r*(1-mu2)**(n-r)
            strings += 1
    counts['ordered_score_string_collisions'] = strings
    coverage = 0
    alpha=F(1,10)
    for n in range(1,17):
        cis = [clopper_pearson(n,r,alpha,14) for r in range(n+1)]
        for p in [F(j,20) for j in range(21)]:
            fail = sum(F(comb(n,r))*p**r*(1-p)**(n-r)
                       for r,(lo,hi) in enumerate(cis) if not lo <= p <= hi)
            assert fail <= alpha
            coverage += 1
    counts['exact_binomial_coverage_laws'] = coverage
    print(counts)


if __name__ == '__main__':
    main()
