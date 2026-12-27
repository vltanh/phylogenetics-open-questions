#!/usr/bin/env python3
"""Independent exact certificates; no Lean compilation or floating-point proof."""
from pathlib import Path
import re
import sympy as S

ROOT = Path(__file__).resolve().parents[1]
DEFS = (ROOT / 'lean/QuartetKmer/Defs.lean').read_text()

def matrix(name):
    source = re.search(r'def '+name+r' : Mat := (.*?)\n\n', DEFS, re.S).group(1)
    return S.Matrix(S.sympify(source.replace('!', '')))

def vector(name):
    source = re.search(r'def '+name+r' : E := (.*?)\n\n', DEFS, re.S).group(1)
    return S.Matrix(S.sympify(source.replace('!', '')))

p = S.symbols('a b c d h s')
a,b,c,d,h,s = p
pairs = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
base = dict(zip(p,[S.Rational(1,5),S.Rational(2,5),S.Rational(3,5),S.Rational(4,5),0,1]))

def signal(x):
    return 6*x/(1+s)+9*x*x/(1+2*s)

def chart(cherries):
    return S.Matrix([signal(p[i]*p[j]*(1 if (i,j) in cherries else 1-h)) for i,j in pairs])

f = chart({(0,1),(2,3)})
g = chart({(0,3),(1,2)})
J = matrix('jac12')
K = matrix('jac14')
assert f.subs(base) == g.subs(base)
assert f.jacobian(p).subs(base) == J
assert g.jacobian(p).subs(base) == K
for name,A in [('12',J),('14',K)]:
    B = matrix('inv'+name)
    assert A*B == S.eye(6) and B*A == S.eye(6)
    assert A.det() != 0
v = vector('observationDirection')
u = vector('inward12')
w = vector('inward14')
assert J*u == v and K*w == v
assert u[4] == 1 and w[4] == S.Rational(1421,3663)
assert u[4] > 0 and w[4] > 0
assert J.det() == -S.Rational(420860821248,3814697265625)
assert K.det() == -S.Rational(1084879090944,3814697265625)

# Check theorem/Solution sources for forbidden proof holes, while allowing the
# deliberate comparison placeholders in the independent Challenge module.
for source in sorted((ROOT/'lean').rglob('*.lean')):
    if source.name == 'Challenge.lean':
        continue
    clean = re.sub(r'/\-.*?\-/','',source.read_text(),flags=re.S)
    clean = re.sub(r'--[^\n]*','',clean)
    assert not re.search(r'\b(sorry|admit|axiom)\b',clean),source
print('PASS: common star; 72 exact Jacobian entries; four inverse identities;')
print('      two nonzero determinants; common inward direction and positive defects;')
print('      proof/Solution source placeholder scan. Lean compilation NOT run.')
