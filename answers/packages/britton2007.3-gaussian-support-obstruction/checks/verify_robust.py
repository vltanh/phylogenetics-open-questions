#!/usr/bin/env python3
"""Independent exact expansion of the interval certificate (standard library only)."""
import json
from fractions import Fraction as F
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
data = json.loads((HERE / "robust_certificate.json").read_text())
degree = 18

def integral_coefficients(s):
    coefficients = [F(0)] * 19
    for i in range(11):
        for j in range(s + 1):
            coefficients[i+j] += F(comb(10,i)*comb(s,j)*(-1)**j, i+j+1)
    return coefficients

k8 = F(10,9)**10 * F(8,9)**8
k4 = F(10,7)**10 * F(4,7)**4
i4, i8 = integral_coefficients(4), integral_coefficients(8)
gap = [k8*a-k4*b for a,b in zip(i4,i8)]
assert gap == [F(c) for c in data["power_coefficients"]]
lo, hi = F(data["lo"]), F(data["hi"])
assert (lo, hi, data["degree"]) == (F(51,100), F(1), 18)

# Expand the independently computed gap under v = lo + (hi-lo)*u.
transformed = [F(0)] * 19
for k, c in enumerate(gap):
    for j in range(k+1):
        transformed[j] += c*comb(k,j)*lo**(k-j)*(hi-lo)**j

# Expand the supplied Bernstein basis into ordinary powers of u.
den = int(data["denominator"])
numerators = [int(n) for n in data["bernstein_numerators"]]
assert den > 0 and len(numerators) == 19 and min(numerators) > 0
expanded = [F(0)] * 19
for k, n in enumerate(numerators):
    for j in range(19-k):
        expanded[k+j] += F(n,den)*comb(18,k)*comb(18-k,j)*(-1)**j
assert expanded == transformed

# Check that the full CFN parameter interval is the stated one.
q = F(3,17)
assert 4*q/(1+q)**2 == lo
assert 3/(7*lo) < 1 and 1/(9*lo) < 1

# Verify that the Lean source carries these same coefficients, including C(18,k).
source = (HERE.parent / "lean" / "GaussianSupport" / "RobustDefs.lean").read_text()
for k, n in enumerate(numerators):
    assert str(n*comb(18,k)) in source
assert str(den) in source
print("Verified 19 exact coefficient identities, 19 strict coefficient signs, "
      "CFN endpoint mapping, interior modes, and Lean certificate bytes.")
