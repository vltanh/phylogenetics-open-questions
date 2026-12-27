"""Exact checks for the frontier K*(rho, t) of the hybrid above A (Theorem 6) and its data form
(Theorem 7).  Every sign claim used in the proof is reduced here to an identity whose sign is
read off from factors that are positive on the stated range."""
import sympy as sp
from common import (g, x, u, v, rho, L, t, sA, sB, m, K, LY, MXY, K1, K2, gU, nU, q, KU, f,
                    gpoly, P_I, P_II, P_III, P_IIIa, P_IV, P_V, check, is_zero, summary)

y, s = sp.symbols('y s', real=True)
L0 = (2 - rho)/(2*rho)
D_c = (5*rho - 1)*(rho - 1)
Lc = (rho + 1 - sp.sqrt(D_c))/(2*rho)
Lm = (1 + 3*rho - sp.sqrt((9*rho - 1)*(rho - 1)))/(4*rho)
LU0 = (3 - sp.sqrt(9 - 8/rho))/2
c3 = (3*rho - 1 + sp.sqrt(D_c))/(2*rho**2)
kappa = (3*rho - 2)/rho**2

print('== rho <= 1')
check('q(g = L) = 2 rho L (1-L)(L - L0)', is_zero(q.subs(g, L) - 2*rho*L*(1 - L)*(L - L0)))
check('gU - L = gpoly/(1 - rho L)', is_zero(gU - L - gpoly/(1 - rho*L)))
check('discriminant_L(gpoly) = (9 rho - 1)(rho - 1)',
      is_zero(sp.discriminant(gpoly, L) - (9*rho - 1)*(rho - 1)))
check('1 - L0 = (3 rho - 2)/(2 rho)', is_zero(1 - L0 - (3*rho - 2)/(2*rho)))
check('K2(L0) = (3 rho - 2)/rho^2', is_zero(K2.subs(L, L0) - kappa))
check('L0 - 1 = (2 - 3 rho)/(2 rho)  (L0 < 1 iff rho > 2/3)', is_zero(L0 - 1 - (2 - 3*rho)/(2*rho)))
# rho = 1: q = (1-L) g (g - (1-L))
check('rho = 1: q = (1-L) g (g - (1-L))', is_zero(q.subs(rho, 1) - (1 - L)*g*(g - (1 - L))))
check('rho = 1: K2 = 1', is_zero(K2.subs(rho, 1) - 1))
# limit witness of piece I: x -> 0, h1 -> 0, h2 = 1, g = L0
th = {u: 0, v: (1 - g)**2, x: 0}
rho_face = (MXY/(K*LY)).subs(th)
check('face (x, h1, h2) = (0, 0, 1): rho = 2/(1 + 2g)', is_zero(rho_face - 2/(1 + 2*g)))
check('face (0, 0, 1) at g = L0: rho(theta) = rho', is_zero(rho_face.subs(g, L0) - rho))
check('face (0, 0, 1) at g = L0: K = (3 rho - 2)/rho^2', is_zero(K.subs(th).subs(g, L0) - kappa))

print('== rho > 1')
check('K1(g = L) = (2 - L)/rho', is_zero(K1.subs(g, L) - (2 - L)/rho))
check('(2-L)/rho - K2 = f/(rho (1 - rho L))', is_zero((2 - L)/rho - K2 - f/(rho*(1 - rho*L))))
check('f(0) = 2 - rho', is_zero(f.subs(L, 0) - (2 - rho)))
check('f(1/rho) = 1 - rho', is_zero(f.subs(L, 1/rho) - (1 - rho)))
check('discriminant_L(f) = (5 rho - 1)(rho - 1)', is_zero(sp.discriminant(f, L) - D_c))
check('f(L0) = (2 - rho)/4', is_zero(f.subs(L, L0) - (2 - rho)/4))
check('L0 < 1/rho:  1/rho - L0 = 1/2', is_zero(1/rho - L0 - sp.Rational(1, 2)))
check('f(Lc) = 0 (explicit root)', is_zero(sp.expand(f.subs(L, Lc))))
check('gpoly - (rho - 1)(2 - L) = 2 f', is_zero(gpoly - (rho - 1)*(2 - L) - 2*f))
check('gpoly(0) = 2', is_zero(gpoly.subs(L, 0) - 2))
check('gpoly(1/rho) = (1 - rho)/rho', is_zero(gpoly.subs(L, 1/rho) - (1 - rho)/rho))
check('gpoly(2/(3 rho)) = 2/(9 rho)', is_zero(gpoly.subs(L, 2/(3*rho)) - 2/(9*rho)))
check('gpoly(Lm) = 0 (explicit root)', is_zero(sp.expand(gpoly.subs(L, Lm))))
check('nU - L(1 - rho L) = gpoly', is_zero(nU - L*(1 - rho*L) - gpoly))
check('nU(0) = 2, nU(1/rho) = (1 - rho)/rho',
      is_zero(nU.subs(L, 0) - 2) and is_zero(nU.subs(L, 1/rho) - (1 - rho)/rho))
check('nU(LU0) = 0 (explicit root)', is_zero(sp.expand(nU.subs(L, LU0))))
LU0b = (3 + sp.sqrt(9 - 8/rho))/2
check('other root of nU is (3 + sqrt(9 - 8/rho))/2 >= 3/2', is_zero(sp.expand(nU.subs(L, LU0b))))
check('nU(t) = 2 - rho t (3 - t)  (t < LU0 iff rho < 2/(t(3-t)))',
      is_zero(nU.subs(L, t) - (2 - rho*t*(3 - t))))
check('K1(gU(L), L) = KU(L)', is_zero(K1.subs(g, gU) - KU))
check('K2 - KU = (1-L)(rho L (2-L) - 1)/(1 - rho L)^2',
      is_zero(K2 - KU - (1 - L)*(rho*L*(2 - L) - 1)/(1 - rho*L)**2))
check('2(rho L(2-L) - 1) = (rho - 1) L - gpoly', is_zero(2*(rho*L*(2 - L) - 1) - (rho - 1)*L + gpoly))
check('KU(Lm) = (2 - Lm)/rho (since gU(Lm) = Lm)', is_zero(sp.expand(gU.subs(L, Lm) - Lm)))
hU = sp.together(sp.diff(KU, L)*(1 - rho*L)**3)
check('dKU/dL = h/(1 - rho L)^3 with rho h = (y-1)^3 - (rho-1)^2 (3y-1), y = rho L',
      is_zero(rho*hU - ((y - 1)**3 - (rho - 1)**2*(3*y - 1)).subs(y, rho*L)))
check('KU = 0 at L = LU0 (nU = 0)', is_zero(sp.expand(KU.subs(L, LU0)*(1 - rho*LU0)**2)))

print('== the value c3 = (2 - Lc)/rho')
check('f(2 - rho s) = rho (rho^2 s^2 - (3 rho - 1) s + 1)',
      is_zero(f.subs(L, 2 - rho*s) - rho*(rho**2*s**2 - (3*rho - 1)*s + 1)))
check('(2 - Lc)/rho = (3 rho - 1 + sqrt D)/(2 rho^2)', is_zero(sp.expand((2 - Lc)/rho - c3)))
check('(2 - Lc)/rho = (1 - Lc)/(1 - rho Lc) = 1 + Lc - Lc^2  (on f = 0)',
      is_zero(sp.rem(sp.numer(sp.together((2 - L)/rho - (1 + L - L**2))), f, L))
      and is_zero(sp.rem(sp.numer(sp.together((2 - L)/rho - K2)), f, L)))
check('(2 rho^2 s - (3 rho - 1))^2 - D = 4 rho^2 (rho^2 s^2 - (3 rho - 1) s + 1)',
      is_zero((2*rho**2*s - (3*rho - 1))**2 - D_c - 4*rho**2*(rho**2*s**2 - (3*rho - 1)*s + 1)))
check('D - (rho + 1)^2 = 4 rho (rho - 2)  (c3 >= 2/rho iff rho >= 2)',
      is_zero(D_c - (rho + 1)**2 - 4*rho*(rho - 2)))
check('rho = 6/5: Lc = 1/2 and c3 = 5/4 (the largest value of K*)',
      is_zero(Lc.subs(rho, sp.Rational(6, 5)) - sp.Rational(1, 2)) and is_zero(c3.subs(rho, sp.Rational(6, 5)) - sp.Rational(5, 4)))
check('1 + L - L^2 = 5/4 - (L - 1/2)^2', is_zero(1 + L - L**2 - (sp.Rational(5, 4) - (L - sp.Rational(1, 2))**2)))
check('rho = 1: c3 = 1, Lc = Lm = LU0 = 1',
      all(is_zero(e.subs(rho, 1) - val) for e, val in ((c3, 1), (Lc, 1), (Lm, 1), (LU0, 1))))
# limit witness of piece III: x -> 0, h1 = h2 = 1, g = Lc
th3 = {u: g**2, v: (1 - g)**2, x: 0}
r3 = (MXY/(K*LY)).subs(th3)
check('face (x, h1, h2) = (0, 1, 1): rho = (2 - g)/(1 + g - g^2), K = 1 + g - g^2',
      is_zero(r3 - (2 - g)/(1 + g - g**2)) and is_zero(K.subs(th3) - (1 + g - g**2)))
check('f(L) = (2 - L) - rho (1 + L - L^2), so f(g) = 0 iff rho = (2 - g)/(1 + g - g^2)',
      is_zero(f - ((2 - L) - rho*(1 + L - L**2))))
# limit witness of piece V: h1 = 1, h2 -> 0, g = gU(L): rho(theta) = rho and K = KU
xV = (L - gU)/(1 - gU)
thV = {u: gU**2, v: 0, x: xV}
check('face (h1, h2) = (1, 0) at g = gU(L): L_Y = L', is_zero(LY.subs(g, gU).subs(x, xV) - L))
check('face (h1, h2) = (1, 0) at g = gU(L): M = rho K L',
      is_zero((MXY - rho*K*LY).subs(x, xV).subs({u: gU**2, v: 0}).subs(g, gU)))
check('face (h1, h2) = (1, 0) at g = gU(L): K = KU',
      is_zero((K.subs(x, xV).subs({u: gU**2, v: 0}).subs(g, gU)) - KU))

# limit witness of piece IV: x -> 0, g = t, h1 = 1, v = (2 - t)/rho - t(3 - 2t)
vIV = (2 - t)/rho - t*(3 - 2*t)
thIV = {x: 0, u: g**2, v: vIV}
check('face (x, h1) = (0, 1) at g = t, v = (2-t)/rho - t(3-2t): K = (2-t)/rho and M = rho K L',
      is_zero(K.subs(thIV).subs(g, t) - (2 - t)/rho)
      and is_zero((MXY - rho*K*LY).subs(thIV).subs(g, t)))

print('== data coordinates (m = rho s_A s_B)')
mr = rho*sA*sB
check('piece I : s_A rho^2 - 3 rho + 2 = P_I/(s_A s_B^2)',
      is_zero(sA*rho**2 - 3*rho + 2 - P_I.subs(m, mr)/(sA*sB**2)))
check('piece II: s_A(1 - rho s_B) - (1 - s_B) = -P_II',
      is_zero(sA*(1 - rho*sB) - (1 - sB) + P_II.subs(m, mr)))
check('piece III: rho^2 s_A^2 - (3 rho - 1) s_A + 1 = P_III/s_B^2',
      is_zero(rho**2*sA**2 - (3*rho - 1)*sA + 1 - P_III.subs(m, mr)/sB**2))
check('c3 test: 2 rho^2 s_A - (3 rho - 1) = P_IIIa/(s_A s_B^2)',
      is_zero(2*rho**2*sA - (3*rho - 1) - P_IIIa.subs(m, mr)/(sA*sB**2)))
check('piece IV: rho s_A - (2 - s_B) = P_IV/s_B',
      is_zero(rho*sA - (2 - sB) - P_IV.subs(m, mr)/sB))
check('piece V : s_A (1 - rho s_B)^2 - (1 - s_B) nU(s_B) = P_V/s_A',
      is_zero(sA*(1 - rho*sB)**2 - (1 - sB)*nU.subs(L, sB) - P_V.subs(m, mr)/sA))
check('feasibility: nU(s_B) = (2 s_A - (3 - s_B) m)/s_A',
      is_zero(nU.subs(L, sB) - (2*sA - (3 - sB)*mr)/sA))
check('rho = 1: P_V = s_A (1 - s_B)^2 (s_A - (2 - s_B))',
      is_zero(P_V.subs(m, sA*sB) - sA*(1 - sB)**2*(sA - (2 - sB))))
check('rho = 1: P_IIIa = 2 s_A s_B^2 (s_A - 1)', is_zero(P_IIIa.subs(m, sA*sB) - 2*sA*sB**2*(sA - 1)))

print('== each boundary piece is the image of a face of the closed parameter box of A')
from common import pA, pB
def data_on(face):
    th = {k: val for k, val in face.items() if k not in (pA, pB)}
    a_ = face.get(pA, pA); b_ = face.get(pB, pB)
    return {sA: a_*K.subs(th), sB: b_*LY.subs(th), m: a_*b_*MXY.subs(th)}
faces = [
    ('I  : x = 0, h1 = 0, h2 = 1, p_A = 1', P_I, {x: 0, u: 0, v: (1 - g)**2, pA: 1}),
    ('II : h2 = 1, p_A = p_B = 1 (any g, x, h1)', P_II, {v: (1 - g)**2, pA: 1, pB: 1}),
    ('III: x = 0, h1 = h2 = 1, p_A = 1', P_III, {x: 0, u: g**2, v: (1 - g)**2, pA: 1}),
    ('IV : x = 0, h1 = 1, p_A = p_B = 1 (any h2)', P_IV, {x: 0, u: g**2, pA: 1, pB: 1}),
    ('V  : h1 = 1, h2 = 0, p_A = p_B = 1 (any g, x)', P_V, {u: g**2, v: 0, pA: 1, pB: 1}),
]
for name, P, face in faces:
    check('piece ' + name + ' maps into {P = 0}', is_zero(P.subs(data_on(face), simultaneous=True)))

summary()
