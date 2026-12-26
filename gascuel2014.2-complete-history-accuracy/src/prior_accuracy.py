#!/usr/bin/env python3
"""Exact complete-history MAP success for arbitrary binary root priors.

The root prior alpha is P(root = 0); all leaf states are observed. Every edge
flips independently with common probability p in [0,1/2]. The objective
requires all hidden internal states to be jointly correct.

O(n) exact arithmetic operations on a rooted binary tree with n leaves.
Bit complexity is not claimed linear.
"""
from fractions import Fraction


def leaves(tree):
    return 1 if tree is None else leaves(tree[0]) + leaves(tree[1])


def histogram(tree, t):
    """Five gap weights ordered -2,-1,0,1,2.

    Leaf entries -1 and +1 are only sign sentinels, not incompatible
    root assignments. At a fork, all indices are actual root cost gaps.
    """
    if tree is None:
        return (0, 1, 0, 1, 0)
    a, b = histogram(tree[0], t), histogram(tree[1], t)
    an, a0, ap = a[0] + a[1], a[2], a[3] + a[4]
    bn, b0, bp = b[0] + b[1], b[2], b[3] + b[4]
    return (an*bn,
            an*b0+a0*bn,
            a0*b0+t*(an*bp+ap*bn),
            ap*b0+a0*bp,
            ap*bp)


def prior_accuracy(tree, p, alpha):
    """Exact Bayes success, with None the observed single-leaf tree."""
    p, alpha = Fraction(p), Fraction(alpha)
    if not 0 <= p <= Fraction(1, 2):
        raise ValueError("p must be in [0,1/2]")
    if not 0 <= alpha <= 1:
        raise ValueError("alpha must be in [0,1]")
    if tree is None:
        return Fraction(1)
    t = p/(1-p)
    h = histogram(tree, t)
    beta = 1-alpha
    value = (h[0]*max(alpha*t*t, beta)
             + h[1]*max(alpha*t, beta)
             + h[2]*max(alpha, beta)
             + h[3]*max(alpha, beta*t)
             + h[4]*max(alpha, beta*t*t))
    return (1-p)**(2*(leaves(tree)-1))*value


def uniform_recurrence(n, p):
    p = Fraction(p)
    if n == 1:
        return Fraction(1)
    older, newer = Fraction(1), 1-p
    for _ in range(3, n+1):
        older, newer = newer, (1-p)**2*newer+2*p*(1-p)**3*older
    return newer


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("shape", choices=("balanced4","comb4"))
    parser.add_argument("p", type=Fraction)
    parser.add_argument("alpha", type=Fraction)
    args=parser.parse_args()
    tree = ((None,None),(None,None)) if args.shape=="balanced4" else (None,(None,(None,None)))
    print(prior_accuracy(tree,args.p,args.alpha))
