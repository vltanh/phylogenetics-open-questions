#!/usr/bin/env python3
"""Exact binomial confidence limits and sharp cherry-length calibration.

The binomial procedure is classical Clopper--Pearson; the new transformation
uses the nuisance-independent n-taxon envelope proved in the manuscript.
"""
from __future__ import annotations
import argparse
import json
import math
from fractions import Fraction as F


def binomial_tail(n: int, r: int, p: F, upper: bool) -> F:
    """P_p[X>=r] if upper, otherwise P_p[X<=r], exactly."""
    a, d = p.numerator, p.denominator
    indices = range(r, n + 1) if upper else range(r + 1)
    return F(sum(math.comb(n, j) * a**j * (d-a)**(n-j) for j in indices), d**n)


def clopper_pearson(n: int, r: int, alpha: F = F(1, 20), bits: int = 36) -> tuple[F, F]:
    """Conservative rational outer approximation of the classical exact limits."""
    if n <= 0 or not 0 <= r <= n or not 0 < alpha < 1 or bits < 1:
        raise ValueError('Require n>0, 0<=r<=n, 0<alpha<1, bits>=1.')
    target = alpha / 2
    lo_bound = F(0)
    if r:
        lo, hi = F(0), F(1)
        for _ in range(bits):
            mid = (lo + hi) / 2
            if binomial_tail(n, r, mid, True) < target:
                lo = mid
            else:
                hi = mid
        lo_bound = lo
    hi_bound = F(1)
    if r < n:
        lo, hi = F(0), F(1)
        for _ in range(bits):
            mid = (lo + hi) / 2
            if binomial_tail(n, r, mid, False) > target:
                lo = mid
            else:
                hi = mid
        hi_bound = hi
    return lo_bound, hi_bound


def calibrate(taxa: int, lo: F, hi: F) -> dict:
    if taxa < 3 or not 0 <= lo <= hi <= 1:
        raise ValueError('Require taxa>=3 and 0<=lower<=upper<=1.')
    qlo, qhi = F(2, 3), 1 - F(2, 3*(taxa-1))
    ans = {'taxa': taxa, 'mean_interval': [str(lo), str(hi)],
           'failure_factor': [str(qlo), str(qhi)]}
    if lo > qhi or hi == 0:
        ans['finite_length_compatible'] = False
        ans['reason'] = 'The interval misses all positive finite-length model means.'
        return ans
    xlo, xhi = lo / qhi, min(F(1), hi / qlo)
    ans.update(finite_length_compatible=True,
               survival_interval=[str(xlo), str(xhi)],
               length_interval_coalescent_units=[-math.log(float(xhi)),
                   None if xlo == 0 else -math.log(float(xlo))],
               upper_null_means_infinity=xlo == 0)
    return ans


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--taxa', required=True, type=int)
    ap.add_argument('--loci', type=int)
    ap.add_argument('--failures', type=int, help='Genes without the focal cherry clade.')
    ap.add_argument('--alpha', default='1/20', type=F)
    ap.add_argument('--bits', default=36, type=int)
    ap.add_argument('--lower', type=F)
    ap.add_argument('--upper', type=F)
    args = ap.parse_args()
    if args.loci is not None or args.failures is not None:
        if args.loci is None or args.failures is None or args.lower is not None or args.upper is not None:
            ap.error('Use either --loci/--failures or --lower/--upper.')
        lo, hi = clopper_pearson(args.loci, args.failures, args.alpha, args.bits)
        ans = calibrate(args.taxa, lo, hi)
        ans['confidence'] = str(1-args.alpha)
        ans['assumption'] = 'Independent identically distributed exact gene trees and a known species cherry.'
    elif args.lower is not None and args.upper is not None:
        ans = calibrate(args.taxa, args.lower, args.upper)
        ans['assumption'] = 'User-supplied interval covers the population mean.'
    else:
        ap.error('Supply --loci/--failures or --lower/--upper.')
    print(json.dumps(ans, indent=2))


if __name__ == '__main__':
    main()
