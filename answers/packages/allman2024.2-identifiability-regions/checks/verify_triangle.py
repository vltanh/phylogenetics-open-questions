"""Exact checks of every computation in the proofs of Theorems 1 and 2 of docs/paper.md (blocks of
two taxa or more). Each check is a polynomial or rational identity, a Groebner basis, or an exact
sign decision; nothing uses floating point. Prints PASS or FAIL per item and overall."""
import sys
import sympy as sp

sys.path.insert(0, __import__('os').path.dirname(__file__))
from triangle import al, be, ta, P, sX_, PHI, DEN, N1, N2, H1, H2, KC

ok_all = True


def check(name, cond):
    global ok_all
    ok_all &= bool(cond)
    print(('PASS ' if cond else 'FAIL ') + name)


def zero(e):
    return sp.simplify(sp.together(e)) == 0


g, x, h1, h2 = sp.symbols('gamma x h1 h2', positive=True)
P0 = sp.symbols('P0')

# ---------------------------------------------------------------- Lemma 3.1: the chart
c = g*(1 - g); u = g**2*h1; v = (1 - g)**2*h2
K = u + v + c*(3 - x); LY = g + (1 - g)*x; LZ = 1 - g + g*x
MXY = u + x*v + 2*c; MXZ = x*u + v + 2*c
A, B, T = MXY/(K*LY), MXZ/(K*LZ), x/(LY*LZ)
fw = {P: LY, ta: T, al: A, be: B}
xc = ta*P*(1 - P)/(1 - ta*P); gc = P*(1 - ta)/PHI
check('3.1 chart: x = tau P(1-P)/(1-tau P) along the forward map', zero(xc.subs(fw) - x))
check('3.1 chart: gamma = P(1-tau)/phi along the forward map', zero(gc.subs(fw) - g))
check('3.1 chart: L_Z = (1-P)/(1-tau P)', zero(((1 - P)/(1 - ta*P)).subs(fw) - LZ))
check('3.1 chart: K = P(1-P)(1-tau)/Den', zero((P*(1 - P)*(1 - ta)/DEN).subs(fw) - K))
check('3.1 chart: h1 = (1-P) n1 / (P (1-tau) Den)', zero(((1 - P)*N1/(P*(1 - ta)*DEN)).subs(fw) - h1))
check('3.1 chart: h2 = P (1-tau) n2 / ((1-P)(1-tau P) Den)',
      zero((P*(1 - ta)*N2/((1 - P)*(1 - ta*P)*DEN)).subs(fw) - h2))
check('3.1 chart: (1-P) n1 - P(1-tau) Den = phi H1 (h1 <= 1 iff H1 <= 0)',
      sp.expand((1 - P)*N1 - P*(1 - ta)*DEN - PHI*H1) == 0)
check('3.1 chart: P(1-tau) n2 - (1-P)(1-tau P) Den = phi H2 (h2 <= 1 iff H2 <= 0)',
      sp.expand(P*(1 - ta)*N2 - (1 - P)*(1 - ta*P)*DEN - PHI*H2) == 0)
# the inverse lands in the open square: x < 1 and gamma < 1 by identities
check('3.1 chart: 1 - tau P - tau P(1-P) = 1 - tau P(2-P)  (x < 1)',
      sp.expand((1 - ta*P) - ta*P*(1 - P) - (1 - ta*P*(2 - P))) == 0)
check('3.1 chart: phi - P(1-tau) = (1-P)(1-tau P)  (gamma < 1)',
      sp.expand(PHI - P*(1 - ta) - (1 - P)*(1 - ta*P)) == 0)
check('3.1 chart: phi = (1-P)^2 + (1-tau) P (2-P)  (phi > 0)',
      sp.expand(PHI - (1 - P)**2 - (1 - ta)*P*(2 - P)) == 0)
# forward then chart recovers the parameters (the identities above), and chart then forward
gx = {g: gc, x: xc}
for name, ex in [('L_Y = P', LY - P), ('tau', T - ta)]:
    check('3.1 chart then forward: ' + name, zero(ex.subs(gx)))

# ---------------------------------------------------------------- Lemma 3.2: the map (h1, h2) -> (alpha, beta)
J = sp.Matrix([[sp.diff(A, h1), sp.diff(A, h2)], [sp.diff(B, h1), sp.diff(B, h2)]]).det()
check('3.2 det d(alpha, beta)/d(h1, h2) = -gamma^3 (1-gamma)^3 (1-x)^3 / (L_Y L_Z K^3), never zero',
      zero(J + g**3*(1 - g)**3*(1 - x)**3/(LY*LZ*K**3)))

# ---------------------------------------------------------------- Section 2.2: the ratio identities
w = g*(1 - g)*(1 - x)**2
check('2.2 1 - tau = gamma(1-gamma)(1-x)^2/(L_Y L_Z)', zero(1 - T - w/(LY*LZ)))
check('2.2 K((alpha-1) L_Y + (beta-1) L_Z) = gamma(1-gamma)(1-x)^2', zero(K*((A - 1)*LY + (B - 1)*LZ) - w))
check('2.2 alpha + beta - 2 tau = gamma(1-gamma)(1-x)^2 (gamma h1 + (1-gamma) h2 + 2)/(K L_Y L_Z)',
      zero(A + B - 2*T - w*(g*h1 + (1 - g)*h2 + 2)/(K*LY*LZ)))

# ---------------------------------------------------------------- Lemma 6.1: edges and envelopes
D1 = 2*P**3*ta**2 - P**3*ta - 3*P**2*ta**2 + 3*P*ta - 1
D2 = 3*P**2*ta - P**2 - 4*P*ta + 2
D3 = P**3*ta - 3*P**2*ta + 3*P*ta - 1
D4 = 2*P**2*ta - P**2 - 4*P*ta + 2*P + 1
check('6.1 D3 = -(1-tau) - tau(1-P)^3 < 0', sp.expand(D3 + (1 - ta) + ta*(1 - P)**3) == 0)


def envelope(f):
    s = sp.solve([f, sp.diff(f, P)], [al, be], dict=True)
    assert len(s) == 1
    return s[0]


cases = [
    # family, side quantity w that is > 0 on the edge's relative interior, expected d2 * w
    ('n1 (h1 = 0)', N1, DEN, 6*P**2*ta*(1 - ta)**3*(1 - ta*P)*PHI**2/D1**2),
    ('n2 (h2 = 0)', N2, DEN, 6*ta*(1 - P)**2*(1 - ta)*PHI**2/D3**2),
    ('H1 (h1 = 1)', H1, -H2, -4*P**2*(1 - P)**2*(1 - ta)**4/D2**2),
    ('H2 (h2 = 1)', H2, -H1, -4*P**2*(1 - P)**2*(1 - ta)**4/D4**2),
]
for name, f, w, expect in cases:
    s = envelope(f)
    d2 = sp.diff(f, P, 2).subs(s)
    check(f'6.1 {name}: (d^2 f/dP^2)(envelope point) * w(envelope point) = {expect}',
          zero(d2*w.subs(s) - expect))


def lin(f):
    f = sp.expand(f)
    return f.coeff(al), f.coeff(be), f.subs({al: 0, be: 0})


(a1, b1, c1), (a2, b2, c2) = lin(N1), lin(sp.diff(N1, P))
check('6.1 n1: det = -2(P tau - 1) D1 and the minor a1 c2 - a2 c1 = 2 (P tau - 1)^4 (inconsistent where det = 0)',
      sp.expand(a1*b2 - a2*b1 + 2*(P*ta - 1)*D1) == 0 and sp.expand(a1*c2 - a2*c1 - 2*(P*ta - 1)**4) == 0)
(a1, b1, c1), (a2, b2, c2) = lin(N2), lin(sp.diff(N2, P))
check('6.1 n2: det = 2 D3, never zero', sp.expand(a1*b2 - a2*b1 - 2*D3) == 0)
for name, f in [('H1', H1), ('H2', H2)]:
    (a1, b1, c1), (a2, b2, c2) = lin(f), lin(sp.diff(f, P))
    G = sp.groebner([a1*b2 - a2*b1, a1*c2 - a2*c1, b1*c2 - b2*c1], P, ta, order='lex')
    check(f'6.1 {name}: the Groebner basis of (det, minors) contains (tau-1)^2 (no singular consistent system for tau < 1)',
          any(sp.expand(q - (ta - 1)**2) == 0 for q in G.exprs))

# ---------------------------------------------------------------- Lemma 6.2: the fold of K > s_X
s = envelope(KC)
check('6.2 fold: d^2 Kc/dP^2 at the envelope point = -2(1-tau)^2/phi < 0',
      zero(sp.diff(KC, P, 2).subs(s) + 2*(1 - ta)**2/PHI))
check('6.2 fold: Kc is a quadratic in P, so the fold is disc_P(Kc) = 0', sp.degree(KC, P) == 2)
check('6.2 fold: disc_P(Kc) = ((1-tau) - sX(alpha-beta))^2 - 4 sX (beta-1)((1-tau) - sX tau(alpha-1))',
      sp.expand(sp.discriminant(KC, P) - (((1 - ta) - sX_*(al - be))**2 - 4*sX_*(be - 1)*((1 - ta) - sX_*ta*(al - 1)))) == 0)

# ---------------------------------------------------------------- Lemma 6.3: the ends P -> 0, 1
check('6.3 P = 0: Den = beta - 1 and n1 = 2(1 - beta)',
      sp.expand(DEN.subs(P, 0) - (be - 1)) == 0 and sp.expand(N1.subs(P, 0) - 2*(1 - be)) == 0)
check('6.3 P = 1: Den = (1-tau)(alpha - 1) and n2 = 2(1-tau)(1 - alpha)',
      sp.expand(DEN.subs(P, 1) - (1 - ta)*(al - 1)) == 0 and sp.expand(N2.subs(P, 1) - 2*(1 - ta)*(1 - al)) == 0)

# ---------------------------------------------------------------- Lemma 6.4: the corner (1,1) is covered
s11 = sp.solve([H1, H2], [al, be], dict=True)[0]
v11 = {al: s11[al].subs(P, P0), be: s11[be].subs(P, P0)}
Dv = 2*P0**2*ta - P0**2 - 3*P0*ta + P0 + 1
check('6.4 Dv = (1-tau)(1 + P0 - P0^2) + tau(1-P0)^2 > 0', sp.expand(Dv - (1 - ta)*(1 + P0 - P0**2) - ta*(1 - P0)**2) == 0)
check('6.4 H1(P; v11(P0)) = -(P - P0)(1-tau)^2 (P(1+P0) - 2 P0)/Dv',
      zero(H1.subs(v11) + (P - P0)*(1 - ta)**2*(P*(1 + P0) - 2*P0)/Dv))
check('6.4 H2(P; v11(P0)) = (P - P0)(1-tau)^2 (P(P0 - 2) + P0)/Dv',
      zero(H2.subs(v11) - (P - P0)*(1 - ta)**2*(P*(P0 - 2) + P0)/Dv))
Gq = 3*P0**2*ta - P0**2 - 5*P0*ta + P0 + 2
check('6.4 G = (1-tau)(2-P0)(1+P0) + 2 tau (1-P0)^2 > 0', sp.expand(Gq - (1 - ta)*(2 - P0)*(1 + P0) - 2*ta*(1 - P0)**2) == 0)
C1 = 3*P0**3*ta**2 - 4*P0**3*ta + 2*P0**3 + P0**2*ta**2 - 7*P0**2*ta + 3*P0**2 + 3*P0*ta - 1
C2 = 3*P0**3*ta + 2*P0**3 - 5*P0**2*ta - 9*P0**2 + P0*ta + 12*P0 - 4
r1 = 2*P0/(1 + P0); r2 = P0/(2 - P0)
check('6.4 at r1: Den Dv = P0(1-P0)(1-tau) G/(1+P0)^2', zero(DEN.subs(v11).subs(P, r1)*Dv - P0*(1 - P0)*(1 - ta)*Gq/(1 + P0)**2))
check('6.4 at r1: n1 Dv = 2 P0^2 (1-tau)^2 G/(1+P0)^2', zero(N1.subs(v11).subs(P, r1)*Dv - 2*P0**2*(1 - ta)**2*Gq/(1 + P0)**2))
check('6.4 at r1: n2 Dv = -(1-P0)^2 C1/(1+P0)^3', zero(N2.subs(v11).subs(P, r1)*Dv + (1 - P0)**2*C1/(1 + P0)**3))
check('6.4 at r2: Den Dv = P0(1-P0)(1-tau) G/(2-P0)^2', zero(DEN.subs(v11).subs(P, r2)*Dv - P0*(1 - P0)*(1 - ta)*Gq/(2 - P0)**2))
check('6.4 at r2: n1 Dv = P0^2 (1-tau)^2 C2/(2-P0)^3', zero(N1.subs(v11).subs(P, r2)*Dv - P0**2*(1 - ta)**2*C2/(2 - P0)**3))
check('6.4 at r2: n2 Dv = 2(1-P0)^2 (2 - P0 - P0 tau) G/(2-P0)^3', zero(N2.subs(v11).subs(P, r2)*Dv - 2*(1 - P0)**2*(2 - P0 - P0*ta)*Gq/(2 - P0)**3))
# C1 < 0 or C2 > 0 on (0,1)^2: a cylindrical decomposition over tau
res = sp.factor(sp.resultant(C1, C2, P0))
d1 = sp.factor(sp.discriminant(C1, P0)); d2 = sp.factor(sp.discriminant(C2, P0))
lc1 = sp.Poly(C1, P0).LC(); lc2 = sp.Poly(C2, P0).LC()
crit = [res, d1, d2, lc1, lc2, C1.subs(P0, 0), C1.subs(P0, 1), C2.subs(P0, 0), C2.subs(P0, 1)]
inner = []
for e in crit:
    pe = sp.Poly(e, ta)
    if pe.degree() > 0:
        inner += [r for r in pe.real_roots() if 0 < r < 1]
check('6.4 C1/C2: no critical value of tau in (0,1) (resultant, discriminants, leading coefficients, values at P0 = 0, 1)',
      inner == [])
tv = sp.Rational(1, 2)
c1 = C1.subs(ta, tv); c2 = C2.subs(ta, tv)
# simultaneous isolation of the roots of C1 and C2 by disjoint rational intervals; on an interval
# isolating a root of one polynomial the other has no root, so its sign there is its sign at a
# rational point of the interval (exact)
iv = sp.intervals([c1, c2], strict=True)
pts = [(a, b, set(k)) for (a, b), k in iv if b > 0 and a < 1]
good = all(0 < a and b < 1 for a, b, k in pts)
edges = [sp.Integer(0)] + sorted([q for a, b, k in pts for q in (a, b)]) + [sp.Integer(1)]
for a, b in zip(edges[::2], edges[1::2]):
    m = (a + b)/2      # a point of an open cell between isolating intervals
    good &= bool(c1.subs(P0, m) < 0 or c2.subs(P0, m) > 0)
for a, b, k in pts:
    m = (a + b)/2      # inside the isolating interval: the other polynomial's sign at the root
    v1 = 0 if 0 in k else sp.sign(c1.subs(P0, m)); v2 = 0 if 1 in k else sp.sign(c2.subs(P0, m))
    good &= bool(v1 < 0 or v2 > 0)
check('6.4 C1/C2: at tau = 1/2 every cell and every root has C1 < 0 or C2 > 0', good)

# ---------------------------------------------------------------- Theorem 1: corner surfaces
gx = {g: gc, x: xc}
def corner_point(i, j):
    return {al: sp.simplify(A.subs({h1: i, h2: j}).subs(gx)), be: sp.simplify(B.subs({h1: i, h2: j}).subs(gx))}
SIG = {
    '00': 3*al**3*be - 2*al**3 - 16*al**2*be**2*ta + 6*al**2*be**2 + 12*al**2*be*ta - 6*al**2*be + 3*al*be**3
          + 12*al*be**2*ta - 6*al*be**2 - 4*al*be*ta**2 - 2*be**3,
    '01': al**4 + 5*al**3*be*ta - 6*al**3*be - 6*al**3*ta + 2*al**3 - 25*al**2*be**2*ta**2 + 20*al**2*be**2*ta
          + 20*al**2*be*ta**2 - 14*al**2*be*ta + 4*al**2*be + 4*al**2*ta - 3*al*be**3*ta + 34*al*be**2*ta**2
          - 18*al*be**2*ta - 3*al*be*ta**3 - 18*al*be*ta**2 + al*be*ta + 2*be**3*ta - 12*be**2*ta**2 + 4*be**2*ta
          + 2*be*ta**3 + 4*be*ta**2 + 2*be*ta,
    '11': al**2 + 9*al*be*ta - 7*al*be - 7*al*ta + 3*al + be**2 - 7*be*ta + 3*be + ta**2 + 3*ta,
}
SIG['10'] = sp.expand(-SIG['01'].subs({al: be, be: al}, simultaneous=True))
for k, f in SIG.items():
    i, j = int(k[0]), int(k[1])
    check(f'Thm 1 the corner (h1, h2) = ({i}, {j}) of every quadrilateral lies on Sigma_{k} (degree {sp.Poly(f, al, be, ta).total_degree()})',
          zero(f.subs(corner_point(i, j))))
pairs = {'00': (N1, N2), '01': (N1, H2), '10': (N2, H1), '11': (H1, H2)}
for k, (f1, f2) in pairs.items():
    r = sp.resultant(f1, f2, P)
    check(f'Thm 1 Sigma_{k} divides res_P of its two edge polynomials', sp.rem(sp.Poly(r, al), sp.Poly(SIG[k], al)).is_zero or
          sp.cancel(r/SIG[k]).is_polynomial(al, be, ta))

print('ALL PASS' if ok_all else 'SOME CHECKS FAILED')
sys.exit(0 if ok_all else 1)
