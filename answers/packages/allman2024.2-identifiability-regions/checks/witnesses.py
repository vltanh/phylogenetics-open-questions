"""Exact witnesses that three kinds of hypersurface of Theorem 1, which random sampling rarely hits,
carry boundary points of I_X. A point d that is the limit of images Phi_X(theta_k) and is not in
I_X (exact test) is a boundary point of I_X."""
import sys
import sympy as sp
sys.path.insert(0, __import__('os').path.dirname(__file__))
from triangle import forward, fibre_X, ratios, al, be, ta, P, sX_, DEN, H1, H2, KC, N1, N2

R = sp.Rational
ok_all = True


def report(name, cond):
    global ok_all
    ok_all &= bool(cond)
    print(('PASS ' if cond else 'FAIL ') + name)


# 1. the face h1 = 1, p_Y = 1 (E_Y: H1(s_Y) = 0), and 2. the face h2 = 1, p_Z = 1 (E_Z: H2(P_Z) = 0)
for name, theta, poly, at in [
        ('E_Y: H1(s_Y) = 0', (R(63450, 119087), R(1863, 120950), R(1), R(43, 50), R(1, 10), R(1), R(49, 50)), H1, 'Y'),
        ('E_Z: H2(P_Z) = 0', (R(62700, 194489), R(2211, 196700), R(77, 100), R(1), R(47, 50), R(21, 25), R(1)), H2, 'Z')]:
    d = forward(theta)                       # the limit of forward(theta with the stem slightly below 1)
    a, b, t = ratios(d)
    Pv = d[1] if at == 'Y' else (1 - d[2])/(1 - t*d[2])
    on = poly.subs({al: a, be: b, ta: t, P: Pv}) == 0
    report(f'{name}: the face point lies on the hypersurface', on)
    report(f'{name}: the face point is not in I_X (exact), so it is a boundary point', not fibre_X(d))

# 3. the fold: a point of the face p_X = 1 where K is stationary along the fibre
tv, P0, a = R(17, 20), R(3, 4), R(21, 20)
bsym = sp.symbols('b')
Kfun = P*(1 - P)*(1 - ta)/DEN
dK = sp.numer(sp.together(sp.diff(Kfun, P).subs({al: a, ta: tv}).subs(P, P0)))
b = sp.solve(dK.subs(be, bsym), bsym)[0]
Kmax = Kfun.subs({al: a, be: b, ta: tv, P: P0})
sub = {al: a, be: b, ta: tv, P: P0}
h_ok = all(e.subs(sub) > 0 for e in (DEN, N1, N2, -H1, -H2))
report(f'fold: at alpha = {a}, tau = {tv}, P0 = {P0}, beta = {b}: dK/dP = 0 and h1, h2 in (0,1) there', h_ok)
d2K = sp.diff(Kfun, P, 2).subs(sub)
report('fold: K has a strict local maximum in P there (d^2K/dP^2 < 0)', d2K < 0)
sY, sZ = R(1, 2), R(1, 10)
PZ = (1 - sZ)/(1 - tv*sZ)
report('fold: P0 lies in (s_Y, P_Z)', sY < P0 < PZ)
def data(sX):
    sXv, sYv, sZv = sX, sY, sZ
    return (sXv, sYv, sZv, a*sXv*sYv, b*sXv*sZv, tv*sYv*sZv)
d = data(Kmax)
fold = sp.discriminant(KC, P).subs({al: a, be: b, ta: tv, sX_: Kmax})
report('fold: the point lies on disc_P(Kc) = 0', sp.simplify(fold) == 0)
report('fold: with s_X slightly below K(P0) the point is in I_X (exact)', bool(fibre_X(data(Kmax*(1 - R(1, 10**6))))))
report('fold: at s_X = K(P0) the point is not in I_X (exact), so it is a boundary point', not fibre_X(d))
print('ALL PASS' if ok_all else 'SOME CHECKS FAILED')
sys.exit(0 if ok_all else 1)
