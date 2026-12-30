#!/usr/bin/env python3
"""Exact coefficient certificate for the cherry-balanced switched minimum.

Uses integer binomial arithmetic only. --write regenerates the Lean
certificate. With no argument it checks the generated source.
"""
from pathlib import Path
from math import comb
from collections import defaultdict
import argparse,json
ROOT=Path(__file__).resolve().parents[1]
# Monomials of H(u,v) as coefficient, u-exponent, v-exponent.
SOURCE=[(-6,13,13),(8,13,7),(-4,12,12),(1,12,0),(4,7,13),(-6,7,7),(3,0,12)]
N=26
terms=defaultdict(int)
for c,a,b in SOURCE:
    # Substitute u=v+h and homogenize with v+h+k=1.
    for j in range(a+1):
        va=a-j+b; ha=j; c0=c*comb(a,j); gap=N-va-ha
        for i in range(gap+1):
            for l in range(gap-i+1):
                terms[va+i,ha+l,gap-i-l]+=c0*comb(gap,i)*comb(gap-i,l)
terms={k:v for k,v in terms.items() if v}
assert len(terms)==299 and min(terms.values())>0
assert terms[25,0,1]==48
remainder={k:v for k,v in terms.items() if k!=(25,0,1)}
def monomial(c,ijk):
    s=str(c)
    for name,power in zip(('v','h','k'),ijk):
        if power:s+='*'+name+(f'^{power}' if power!=1 else '')
    return s
body=' +\n    '.join(monomial(c,k) for k,c in sorted(remainder.items(),reverse=True))
lean='''module

public import RateThreshold.BalancedModel

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

namespace RateThreshold

/-- The degree-26 simplex certificate with the term 48*v^25*k separated. -/
def balancedCertificateRemainder (v h k : ℝ) : ℝ :=
    '''+body+'''

theorem balanced_certificate_nonneg {v h k : ℝ}
    (hv : 0 ≤ v) (hh : 0 ≤ h) (hk : 0 ≤ k) :
    0 ≤ balancedCertificateRemainder v h k := by
  unfold balancedCertificateRemainder
  positivity

theorem balanced_certificate_identity (u v : ℝ) :
    -6*u^13*v^13+8*u^13*v^7-4*u^12*v^12+u^12+
      4*u^7*v^13-6*u^7*v^7+3*v^12 =
      48*v^25*(1-u) + balancedCertificateRemainder v (u-v) (1-u) := by
  unfold balancedCertificateRemainder
  ring

theorem balanced_switched_endpoint_gap {u v : ℝ}
    (hu : u < 1) (hv : 0 < v) (hvu : v ≤ u) :
    0 < (balancedSame (u^6) (v^6) (u*v) +
      balancedCross (v^6) (u^6) (u*v))/6 -
      balancedFalse (u^6) (v^6) (u*v) := by
  have hrem := balanced_certificate_nonneg hv.le
    (sub_nonneg.mpr hvu) (sub_nonneg.mpr hu.le)
  have hkpos : 0 < 1-u := sub_pos.mpr hu
  have hpos : 0 < 48*v^25*(1-u) := by positivity
  have hid : 32*((balancedSame (u^6) (v^6) (u*v) +
      balancedCross (v^6) (u^6) (u*v))/6 -
      balancedFalse (u^6) (v^6) (u*v)) =
      -6*u^13*v^13+8*u^13*v^7-4*u^12*v^12+u^12+
        4*u^7*v^13-6*u^7*v^7+3*v^12 := by
    unfold balancedSame balancedCross balancedFalse
    ring
  rw [balanced_certificate_identity] at hid
  linarith

end RateThreshold
'''
p=ROOT/'lean/RateThreshold/BalancedCertificate.lean'
parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
if args.write:p.write_text(lean)
else:assert p.read_text()==lean,'Certificate differs from the integer expansion.'
print(json.dumps({'positive_coefficients':len(terms),'degree':N,'strict_coefficient':48}))
