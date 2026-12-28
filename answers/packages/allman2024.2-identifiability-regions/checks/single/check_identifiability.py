"""Exact checks for the identifiability theorems of the (1, n1, n2) case (Theorems 8 and 9)."""
import sympy as sp
from common import (g, x, u, v, h1, h2, rho, L, t, pA, pB, sA, sB, m, c, K, LY, LZ, MXY, K2, nU,
                    P_I, P_II, P_V, swapAB, check, is_zero, summary)

a, b, mm, s, T = sp.symbols('a b mm s T', real=True)
kappa = (3*rho - 2)/rho**2
L0 = (2 - rho)/(2*rho)
K2t = K2.subs(L, t)

print('== hybrid above S (rho < 1)')
check('1 - K2(t) = (1 - rho) t/(1 - rho t)', is_zero(1 - K2t - (1 - rho)*t/(1 - rho*t)))
check('K2 is an involution: K2(K2(t)) = t', is_zero(K2.subs(L, K2t) - t))
check('K2(kappa) = L0', is_zero(K2.subs(L, kappa) - L0))
check('L0 - kappa = (4 - 4 rho - rho^2)/(2 rho^2)', is_zero(L0 - kappa - (4 - 4*rho - rho**2)/(2*rho**2)))
rstar = 2*sp.sqrt(2) - 2
check('4 - 4 rho - rho^2 = 0 at rho = 2 sqrt 2 - 2', is_zero(sp.expand(4 - 4*rstar - rstar**2)))
check('at rho = 2 sqrt2 - 2: kappa = 1/sqrt 2 = diagonal point of 1 - 2s + rho s^2 = 0',
      is_zero(sp.nsimplify(kappa.subs(rho, rstar)) - 1/sp.sqrt(2))
      and is_zero(sp.expand(1 - 2/sp.sqrt(2) + rstar/2)))
check('P_II is symmetric in (s_A, s_B)', is_zero(P_II - swapAB(P_II)))
# S's parameters: Y = A, Z = B
Ssub = {sA: pA*LY, sB: pB*LZ, m: pA*pB*x}
check('P_I in S-parameters = p_A p_B^2 (p_A x^2 - L_Z (x - 2c(1-x)^2))',
      is_zero(P_I.subs(Ssub, simultaneous=True) - pA*pB**2*(pA*x**2 - LZ*(x - 2*c*(1 - x)**2))))
check('swap(P_I) in S-parameters = p_A^2 p_B (p_B x^2 - L_Y (x - 2c(1-x)^2))',
      is_zero(swapAB(P_I).subs(Ssub, simultaneous=True) - pA**2*pB*(pB*x**2 - LY*(x - 2*c*(1 - x)**2))))
check('rho in S-parameters: x/(L_Y L_Z) = x/(x + c(1-x)^2)', is_zero(x/(LY*LZ) - x/(x + c*(1 - x)**2)))
check('kappa(rho(S)) = (x + c(1-x)^2)(x - 2c(1-x)^2)/x^2',
      is_zero(kappa.subs(rho, x/(x + c*(1 - x)**2)) - (x + c*(1 - x)**2)*(x - 2*c*(1 - x)**2)/x**2))

print('== hybrid above A (rho > 1)')
Vp = swapAB(P_V)
check("P_V' = s_B [ s_B (1 - rho s_A)^2 - (1 - s_A) nU(s_A) ] with m = rho s_A s_B",
      is_zero(Vp.subs(m, rho*sA*sB) - sB*(sB*(1 - rho*sA)**2 - (1 - sA)*nU.subs(L, sA))))
Asub = {sA: pA*K, sB: pB*LY, m: pA*pB*MXY}
check("P_V' in A-parameters = p_B [ p_B (L - p_A M)^2 - (1 - p_A K)(2L - (3 - p_A K) p_A M) ]",
      is_zero(Vp.subs(Asub, simultaneous=True)
              - pB*(pB*(LY - pA*MXY)**2 - (1 - pA*K)*(2*LY - (3 - pA*K)*pA*MXY))))
check('rho > 1 in A-parameters: m - s_A s_B = p_A p_B (M - K L)',
      is_zero((m - sA*sB).subs(Asub, simultaneous=True) - pA*pB*(MXY - K*LY)))
PVab = P_V.subs({sA: a, sB: b, m: mm}, simultaneous=True)
PVba = P_V.subs({sA: b, sB: a, m: mm}, simultaneous=True)
check('P_V(a,b,m) - P_V(b,a,m) = (a - b)(1 - m)(a + b - 2)', is_zero(PVab - PVba - (a - b)*(1 - mm)*(a + b - 2)))
check('diagonal: P_V(s,s,rho s^2) = s [ s(1 - rho s)^2 - (1 - s) nU(s) ]',
      is_zero(P_V.subs({sA: s, sB: s, m: rho*s**2}, simultaneous=True)
              - s*(s*(1 - rho*s)**2 - (1 - s)*nU.subs(L, s))))
Cs = rho*(rho + 1)*s**3 - 6*rho*s**2 + 3*(rho + 1)*s - 2
check('fixed point cubic: s(1 - rho s)^2 - (1 - s) nU(s) = rho(rho+1)s^3 - 6 rho s^2 + 3(rho+1)s - 2',
      is_zero(s*(1 - rho*s)**2 - (1 - s)*nU.subs(L, s) - Cs))
check('KU(s) - s = -C(s)/(1 - rho s)^2', is_zero(sp.together(
    (1 - s)*nU.subs(L, s)/(1 - rho*s)**2 - s + Cs/(1 - rho*s)**2)))
check('rho = 1: C(s) = 2 (s - 1)^3', is_zero(Cs.subs(rho, 1) - 2*(s - 1)**3))
# faces of the hybrid above B giving P_V' = 0: h1 = 1, h2 = 0, p_A = p_B = 1 (A at B's gamma node)
Bface = {sB: K.subs({u: g**2, v: 0}), sA: LY, m: MXY.subs({u: g**2, v: 0})}
check("P_V' vanishes on the face h1 = 1, h2 = 0, p_A = p_B = 1 of the hybrid above B",
      is_zero(Vp.subs(Bface, simultaneous=True)))
Aface = {sA: (K.subs({x: 0, u: 0, v: (1 - g)**2})), sB: pB*g, m: pB*MXY.subs({x: 0, u: 0, v: (1 - g)**2})}
check('P_I vanishes on the face x = 0, h1 = 0, h2 = 1, p_A = 1 of the hybrid above A',
      is_zero(P_I.subs(Aface, simultaneous=True)))
# (2 - L)/rho > L_U0 for L < 1/rho, rho > 1: (2 - L)/rho - 1/rho = (1 - L)/rho > 0 and 1/rho > L_U0
check('(2 - L)/rho - 1/rho = (1 - L)/rho', is_zero((2 - L)/rho - 1/rho - (1 - L)/rho))

summary()
