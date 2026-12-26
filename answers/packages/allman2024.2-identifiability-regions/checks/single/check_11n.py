"""Exact checks for Theorem 10, the (1, 1, n-2) case: singletons S1, S2 and a block B.

Hybrid above B: s_B = p_B K.  Hybrid above S1 (or S2): s_B = p_B L_Y or p_B L_Z.
"""
import sympy as sp
from common import g, x, u, v, h1, h2, c, K, LY, LZ, check, is_zero, summary

Kh = K.subs({u: g**2*h1, v: (1 - g)**2*h2})
# upper bound: 1 + c - K = g^2 (1 - h1) + (1-g)^2 (1 - h2) + c x  > 0
check('1 + c - K = g^2(1-h1) + (1-g)^2(1-h2) + c x',
      is_zero(1 + c - Kh - (g**2*(1 - h1) + (1 - g)**2*(1 - h2) + c*x)))
check('5/4 - (1 + c) = (g - 1/2)^2', is_zero(sp.Rational(5, 4) - (1 + c) - (g - sp.Rational(1, 2))**2))
# lower bound: K - 2c = g^2 h1 + (1-g)^2 h2 + c(1 - x) > 0
check('K - 2c = g^2 h1 + (1-g)^2 h2 + c(1-x)', is_zero(Kh - 2*c - (g**2*h1 + (1 - g)**2*h2 + c*(1 - x))))
# the two ends are approached
check('K(1/2, x, 1, 1) = 5/4 - x/4', is_zero(Kh.subs({g: sp.Rational(1, 2), h1: 1, h2: 1}) - (sp.Rational(5, 4) - x/4)))
eps = sp.symbols('epsilon', positive=True)
Ksmall = Kh.subs({g: eps, h1: 1, h2: eps, x: sp.Rational(1, 2)})
check('K(eps, 1/2, 1, eps) -> 0 as eps -> 0', sp.limit(Ksmall, eps, 0) == 0)
# s_B = 1 is attained with p_B < 1
gg, xx, hh1, hh2 = sp.Rational(1, 2), sp.Rational(1, 5), 1, 1
Kv = Kh.subs({g: gg, x: xx, h1: hh1, h2: hh2})
check('K(1/2, 1/5, 1, 1) = 6/5, so p_B = 5/6 gives s_B = 1', Kv == sp.Rational(6, 5) and sp.Rational(5, 6)*Kv == 1)
# L_Y, L_Z in (0, 1): 1 - L_Y = (1-g)(1-x), 1 - L_Z = g(1-x); both > 0 and L > 0
check('1 - L_Y = (1-g)(1-x), 1 - L_Z = g(1-x)',
      is_zero(1 - LY - (1 - g)*(1 - x)) and is_zero(1 - LZ - g*(1 - x)))
summary()
