"""Exact small-locus checks, numerical tail checks and a joint-limit identity."""

from fractions import Fraction
from itertools import product
from math import comb, log, sqrt, pi

import numpy as np
from scipy.integrate import quad
from scipy.stats import norm

from saturation import pair_constant, pair_overflow


def exact_pair_overflow(k, decay, rate, retention):
    # Expand each binomial term in powers of the random pair retention X.
    ans = Fraction(0)
    for m in range((3*k+3)//4, k+1):
        for i in range(m+1):
            for j in range(k-m+1):
                coefficient = (
                    comb(k,m) * comb(m,i) * comb(k-m,j) * (-1)**i
                    * Fraction(3,4)**(m+j) * Fraction(1,4)**(k-m-j)
                )
                ans += coefficient * retention**(i+j) * rate / (rate+2*decay*(i+j))
    return ans


def check_two_leaf_integrals():
    for k, rate, r, x in product(range(1,9), (1,2), (1,2),
                                 (Fraction(1), Fraction(2,3), Fraction(1,4))):
        actual = pair_overflow(k, rate, r, -log(x)/(2*r))
        exact = exact_pair_overflow(k, r, rate, x)
        np.testing.assert_allclose(actual, float(exact), rtol=3e-10, atol=3e-13)


def check_asymptotic():
    for rate, decay, time in ((1.,.5,.2),(1.,1.,.2),(3.,.5,.2)):
        c = pair_constant(rate, decay, time)
        powers = [pair_overflow(k, rate, decay, time) * k**(rate/(4*decay))
                  for k in (2000,20000,200000)]
        assert abs(powers[-1]/c-1) < .015
        assert abs(powers[-1]/c-1) < abs(powers[0]/c-1)


def check_two_coordinate_max():
    # At alpha=1, use the expected range of {0,Z1,Z2} and compare it
    # with an integration using the conditional bivariate normal law.
    for rho in (0., .2, .65, .91):
        def tail(y):
            p12 = quad(lambda x: norm.pdf(x) * norm.cdf((y-rho*x)/sqrt(1-rho*rho)),
                       -np.inf, y, epsabs=1e-10)[0]
            return max(0.,1.-p12)
        maximum = quad(tail, 0, 9, epsabs=1e-9)[0]
        expected = (1+sqrt((1-rho)/2))/sqrt(2*pi)
        np.testing.assert_allclose(maximum, expected, atol=1e-9)


def check_deletion_swap():
    # Conditional on a realized AB-first gene tree, five site categories:
    # all equal, AB only equal, AC only equal, BC only equal, all different.
    first_retention = Fraction(4,5)
    old_retention = Fraction(1,2)
    p0 = (1+3*first_retention**2+6*old_retention+6*first_retention*old_retention)/16
    p_ab = (1+3*first_retention**2)/4-p0
    p_ac = (1+3*old_retention)/4-p0
    p_all_diff = 1-p0-p_ab-2*p_ac
    probabilities = (p0,p_ab,p_ac,p_ac,p_all_diff)
    counts = ((0,0,0),(0,1,1),(1,0,1),(1,1,0),(1,1,1))
    assert min(probabilities) > 0 and p_ab > p_ac
    for k in range(1,7):
        gap = 0.
        for data in product(range(5), repeat=k):
            m = [sum(counts[i][j] for i in data) for j in range(3)]
            if 4*max(m) >= 3*k:
                continue
            swapped = tuple(3-i if i in (1,2) else i for i in data)
            probability = np.prod([probabilities[i] for i in data])
            swapped_probability = np.prod([probabilities[i] for i in swapped])
            assert (m[1]-m[0])*(probability-swapped_probability) >= 0
            gap += float(probability)*log(Fraction(3*k-4*m[0],3*k-4*m[1]))
        assert gap > 0 if k >= 2 else gap == 0


if __name__ == "__main__":
    check_two_leaf_integrals()
    check_asymptotic()
    check_two_coordinate_max()
    check_deletion_swap()
    print("96 exact pair-tail comparisons, 9 long-locus tail checks,")
    print("4 Gaussian-maximum integrals and 19,530 trio site strings passed.")
