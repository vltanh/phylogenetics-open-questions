"""Each boundary polynomial of the images of placements Y and Z (Theorem 1, relabelled), composed
with placement X's coordinate map, is not identically zero on the parameter space: it is nonzero at
an exact rational parameter point. So its zero set is a proper hypersurface (Corollary 3)."""
import sys
import sympy as sp
sys.path.insert(0, __import__('os').path.dirname(__file__))
from triangle import forward, relabel
from surfaces_lib import candidates, al, be, ta, sX, sY, sZ
R = sp.Rational
theta = (R(1, 3), R(2, 5), R(3, 4), R(1, 2), R(2, 3), R(3, 5), R(4, 7))
d = forward(theta)
cand = candidates()
cand['tau=1'] = ta - 1
ok = True
for h in 'YZ':
    sXv, sYv, sZv, mXY, mXZ, mYZ = relabel(d, h)
    vals = {al: mXY/(sXv*sYv), be: mXZ/(sXv*sZv), ta: mYZ/(sYv*sZv), sX: sXv, sY: sYv, sZ: sZv}
    for k, f in cand.items():
        v = f.subs(vals)
        if v == 0:
            ok = False; print('ZERO', h, k)
print('every relabelled boundary polynomial is nonzero at', theta, ':', 'PASS' if ok else 'FAIL')
sys.exit(0 if ok else 1)
