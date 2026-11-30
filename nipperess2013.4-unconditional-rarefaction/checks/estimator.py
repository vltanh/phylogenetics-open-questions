#!/usr/bin/env python3
"""Exact unconditional covariance estimator for fixed-reference PD rarefaction.

All arithmetic is integer/Fraction. The observations are labelled individuals.
The returned value estimates covariance across fresh iid reference samples, not
variance over subsampling a single fixed reference sample.
"""
from fractions import Fraction
from math import comb


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def pair_avoidance(n, a, b, only_b, m, k):
    """Pr(S misses A, T misses B), S,T disjoint of sizes m,k.

    a=|A|, b=|B|, only_b=|B minus A| in the observed labelled population.
    """
    if min(n, a, b, only_b, m, k) < 0 or m+k > n:
        raise ValueError('require nonnegative inputs and m+k <= n')
    overlap = b-only_b
    if not 0 <= overlap <= min(a, b) or a+only_b > n:
        raise ValueError('inconsistent cut counts')
    # Swap the cut/depth pairs to use the smaller sum.
    if m > k:
        return pair_avoidance(n, b, a, a-overlap, k, m)
    numerator = sum(choose(only_b, j) * choose(n-a-only_b, m-j) *
                    choose(n-b-(m-j), k) for j in range(m+1))
    return Fraction(numerator, choose(n, m)*choose(n-m, k))


def mean_pd(observations, edges, m):
    """Mean of PD on every m-subset of the actual observations."""
    n = len(observations)
    if not 0 <= m <= n:
        raise ValueError('require 0 <= m <= n')
    return sum((Fraction(length) * (1-Fraction(choose(n-sum(z in cut for z in observations), m),
                                               choose(n, m))) for cut, length in edges), Fraction())


def covariance_estimate(observations, edges, m, k=None):
    """Unbiased for unconditional Cov(mean_PD_m, mean_PD_k), if m+k<=n.

    It can be signed; do not silently clip or take a square root.
    """
    if k is None:
        k = m
    n = len(observations)
    if min(m, k) < 0 or m+k > n:
        raise ValueError('exact unbiased estimation requires m+k <= n')
    cuts = [frozenset(i for i, z in enumerate(observations) if z in cut) for cut, _ in edges]
    lengths = [Fraction(length) for _, length in edges]
    q_m = [Fraction(choose(n-len(cut), m), choose(n, m)) for cut in cuts]
    q_k = [Fraction(choose(n-len(cut), k), choose(n, k)) for cut in cuts]
    result = Fraction()
    for e, a in enumerate(cuts):
        for f, b in enumerate(cuts):
            j = pair_avoidance(n, len(a), len(b), len(b-a), m, k)
            result += lengths[e]*lengths[f]*(q_m[e]*q_k[f]-j)
    return result


def nested_pair_avoidance(n, a, b, m, k):
    """O(1) form when A is contained in B, so a<=b."""
    if not (0 <= a <= b <= n and 0 <= m and 0 <= k and m+k <= n):
        raise ValueError('invalid nested cuts/depths')
    return Fraction(choose(n-b, k)*choose(n-a-k, m), choose(n, k)*choose(n-k, m))


if __name__ == '__main__':
    obs = (0, 0, 0, 1, 1, 1, 2, 2)
    tree = [(frozenset([0]), 1), (frozenset([1]), 2), (frozenset([2]), 3),
            (frozenset([0, 1]), Fraction(1, 2))]
    print('n =', len(obs), 'm = 2, k = 3')
    print('mean PD at 2:', mean_pd(obs, tree, 2))
    print('mean PD at 3:', mean_pd(obs, tree, 3))
    print('unbiased covariance estimate:', covariance_estimate(obs, tree, 2, 3))
    print('unbiased variance estimate at 2:', covariance_estimate(obs, tree, 2))
