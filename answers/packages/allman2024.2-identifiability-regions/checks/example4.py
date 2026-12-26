"""Example 4 of docs/paper.md, exactly: the hybrid node is identifiable at a rational parameter point
while every published necessary condition for a hybrid above Y holds."""
import sys
import sympy as sp
sys.path.insert(0, __import__('os').path.dirname(__file__))
from triangle import forward, placements, relabel, ratios

R = sp.Rational
theta = (R(1, 2), R(7, 10), R(9, 10), R(1, 5), R(3, 5), R(3, 10), R(3, 10))   # gamma, x, h1, h2, pX, pY, pZ
d = forward(theta)
print('coordinates (s_X, s_Y, s_Z, m_XY, m_XZ, m_YZ) =', d)
rXY, rXZ, rYZ = ratios(d)
print('ratios rho_XY, rho_XZ, rho_YZ =', rXY, rXZ, rYZ)
pl = placements(d)
print('placements whose image contains the point (exact):', pl)


def published(W):
    """The published necessary conditions for a hybrid above W, in W's coordinates."""
    a, b, t = ratios(relabel(d, W))          # rho_W1, rho_W2, rho_12
    s1, s2 = relabel(d, W)[1:3]
    return {'Prop. 9 (G > 0): rho_W1 + rho_W2 > 2 rho_12': a + b > 2*t,
            'Prop. 8: rho_12 < 1': t < 1,
            'Eq. (4), proof of Thm. 11: rho_W1, rho_W2 > 2/3': a > R(2, 3) and b > R(2, 3),
            'non-hybrid blocks: s < 1': s1 < 1 and s2 < 1}


ok = pl == ['X']
for W in 'YZ':
    c = published(W)
    print(f'hybrid above {W}:', {k: bool(v) for k, v in c.items()})
ok &= all(published('Y').values())
print('PASS' if ok else 'FAIL', '(identifiable, and every published condition allows a hybrid above Y)')
sys.exit(0 if ok else 1)
