#!/usr/bin/env python3
"""Independent symbolic all-k coefficients and quotient geometry.

The finite-k sample checks below are diagnostics. The uniform proof is the
coefficient/derivative argument in the manuscript and Lean source, not a finite
test of word lengths. This script never invokes Lean.
"""
from pathlib import Path
import json
import re
import sympy as S

ROOT = Path(__file__).resolve().parents[1]

k, x = S.symbols('k x', positive=True)
a0, a1 = 3*k/2, 3*k*(k-1)
b0, b1 = -3*k/4, -k*(k-1)
assert S.cancel(b0/a0) == -S.Rational(1, 2)
assert S.cancel((b1*a0-b0*a1)/a0**2) == (k-1)/3

w = S.symbols('w0:6')
qa = w[0]+w[5]-w[1]-w[4]
qb = w[0]+w[5]-w[2]-w[3]
Q = S.Matrix([[1,-1,0,0,-1,1], [1,0,-1,-1,0,1]])
B = S.Matrix([[1,1,0,0], [1,0,1,0], [1,0,0,1],
              [0,1,1,0], [0,1,0,1], [0,0,1,1]])
c12 = S.Matrix([0,-1,-1,-1,-1,0])
c14 = S.Matrix([-1,-1,0,0,-1,-1])
N12 = B.row_join(c12).row_join(S.Matrix(w))
N14 = B.row_join(c14).row_join(S.Matrix(w))
assert Q*B == S.zeros(2,4) and B.rank() == 4
assert Q*N12 == S.zeros(2,4).row_join(S.Matrix([[2,qa],[2,qb]]))
assert Q*N14 == S.zeros(2,4).row_join(S.Matrix([[0,qa],[-2,qb]]))
assert S.expand(S.det(S.Matrix([[2,qa],[2,qb]]))-2*(qb-qa)) == 0
assert S.expand(S.det(S.Matrix([[0,qa],[-2,qb]]))-2*qa) == 0
assert S.cancel(N14.inv()*c12)[4] == S.cancel((qb-qa)/qa)

# The normalized row formula is an exact identity, with no asymptotic step.
a,b,A,C,u,v,h,z = S.symbols('a b A C u v h z', nonzero=True)
for cross in (0,1):
    left = a*b*A*(u/a+v/b-cross*h+C/A*z)
    right = A*(b*u+a*v-cross*a*b*h)+a*b*C*z
    assert S.cancel(left-right) == 0

# Linear coefficients of the two quotient functions at x=0.
d,c = S.symbols('d c')
tangent = lambda factor: c+d*factor*x
assert S.expand(tangent(2)+tangent(12)-tangent(3)-tangent(8)) == 3*d*x
assert S.expand(tangent(3)+tangent(8)-tangent(4)-tangent(6)) == d*x

# Independently construct the original binomial signal and differentiate it.
s = S.symbols('s')
for n in range(2,10):
    F = sum(S.binomial(n,j)*3**j*x**j/(1+j*s) for j in range(1,n+1))
    A = S.diff(F,x).subs(s,1)
    C = S.cancel(S.diff(F,s).subs(s,1)/x)
    ratio = C/A
    assert A.subs(x,0) == S.Rational(3*n,2)
    assert C.subs(x,0) == -S.Rational(3*n,4)
    assert S.diff(ratio,x).subs(x,0) == S.Rational(n-1,3)
    eps = S.Rational(1,100*n)
    values = [ratio.subs(x,j*eps**2) for j in [2,3,4,6,8,12]]
    aa = values[0]+values[5]-values[1]-values[4]
    bb = values[0]+values[5]-values[2]-values[3]
    assert aa > 0 and bb-aa > 0

# Compare independent Challenge/Solution statement text without elaborating Lean.
def headers(path):
    text = path.read_text()
    return {name: ' '.join(header.split()) for name,header in
            re.findall(r'^theorem ([A-Za-z0-9_]+)(.*?)\s*:= by', text, re.M|re.S)}

package = ROOT/'lean/palomar/QuartetKmer'
challenge = headers(package/'Challenge.lean')
solution = headers(package/'Solution.lean')
assert challenge == solution
targets = json.loads((package/'comparator.json').read_text())['theorem_names']
assert set(targets) == {'QuartetKmerChallenge.'+name for name in challenge}
assert len(targets) == 16
assert (package/'Challenge.lean').read_text().startswith('import QuartetKmer.AllKDefs\n')
for filename in ['Defs.lean','AllKDefs.lean']:
    assert not re.search(r'^(theorem|lemma|axiom)\s',
        (ROOT/'lean/QuartetKmer'/filename).read_text(),re.M)

print('PASS: symbolic all-k low coefficients; exact quotient maps and inverse coordinate;')
print('      normalized-row identity; derivative signs; diagnostic k=2,...,9 checks.')
print('      Uniform proof uses the positive derivative, not these finite diagnostics.')
print('      16 exact Challenge/Solution headers and comparator targets match.')
print('      Lean compilation NOT run.')
