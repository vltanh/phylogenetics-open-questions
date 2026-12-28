"""Estimate identifiability frequencies for uniform parameters of placement X.

Run python montecarlo.py [N] [SEED] for a floating-point experiment.
For a proposed hybrid W let a,b be the ratios involving W and t the other
ratio. The screening test requires a+b > 2t, t < 1, a,b > 2/3 and both
nonhybrid single entries below 1. See Allman, Baños, Garrote-Lopez and
Rhodes (2024), Propositions 8 and 9 and the proof of Theorem 11.
"""
import sys
import numpy as np
sys.path.insert(0, __import__('os').path.dirname(__file__))
import fast
from fast import forward, placements, relabel, to_ratios, in_R

N = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 11)


def published_allows(d, W):
    a, b, t, sH, s1, s2 = to_ratios(relabel(d, W))   # hybrid block W plays X
    return (a + b > 2*t) and (t < 1) and (a > 2/3) and (b > 2/3) and (s1 < 1) and (s2 < 1)


def precise_placements(d):
    fast.PRECISE = True
    try:
        return placements(d)
    finally:
        fast.PRECISE = False


ident = cert = cert_max = cert_ratio = ratio_only_differs = selfmiss = 0
for _ in range(N):
    th = (rng.uniform(), rng.uniform(), 1 - rng.uniform(), 1 - rng.uniform(),
          rng.uniform(), rng.uniform(), rng.uniform())
    d = forward(th)
    pl = placements(d)
    if 'X' not in pl:
        selfmiss += 1   # floating point misses the point's own placement: redo with 40 digits
        pl = precise_placements(d)
        assert 'X' in pl
    others = [W for W in 'YZ' if W in pl]
    if not others:
        ident += 1
        if not any(published_allows(d, W) for W in 'YZ'):
            cert += 1
        if not any(published_allows(d, W) and max(to_ratios(relabel(d, W))[:2]) > 1 for W in 'YZ'):
            cert_max += 1
        if not any(in_R(*to_ratios(relabel(d, W))[:3]) for W in 'YZ'):
            cert_ratio += 1
    for W in 'YZ':
        if in_R(*to_ratios(relabel(d, W))[:3]) != (W in pl):
            ratio_only_differs += 1
            break
print(f'N = {N}; draws redone with 40-digit arithmetic: {selfmiss}')
print(f'identifiable: {ident/N:.4f}')
print(f'certified by the published conditions: {cert/N:.4f} ({cert/max(ident, 1):.3f} of the identifiable)')
print(f'certified by the published conditions and max(rho_W1, rho_W2) > 1: {cert_max/N:.4f} ({cert_max/max(ident, 1):.3f} of the identifiable)')
print(f'certified by the ratio test alone: {cert_ratio/N:.4f} ({cert_ratio/max(ident, 1):.3f} of the identifiable)')
print(f'the ratio test alone differs from the full test for some other placement: {ratio_only_differs/N:.4f}')
