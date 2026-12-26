"""Exact checks for Theorem 5 (image of the hybrid above the singleton S in the (1, n1, n2) case).

Placement S = X, A = Y, B = Z:  s_A = p_A L_Y, s_B = p_B L_Z, m = p_A p_B x.
"""
import sympy as sp
from common import g, x, pA, pB, sA, sB, m, rho, LY, LZ, check, is_zero, summary

P, Q, a, b = sp.symbols('P Q a b', real=True)

# (1) L_Y L_Z - x = g(1-g)(1-x)^2, so s_A s_B - m = p_A p_B g(1-g)(1-x)^2 > 0
check('L_Y L_Z - x = g(1-g)(1-x)^2', is_zero(LY*LZ - x - g*(1 - g)*(1 - x)**2))
sA_, sB_, m_ = pA*LY, pB*LZ, pA*pB*x
check('s_A s_B - m = p_A p_B g(1-g)(1-x)^2', is_zero(sA_*sB_ - m_ - pA*pB*g*(1 - g)*(1 - x)**2))

# (2) F = 1 - s_A - s_B + m is bilinear in (p_A, p_B) with corner values 1, 1-L_Y, 1-L_Z, 0
F = 1 - sA_ - sB_ + m_
corners = [F.subs({pA: i, pB: j}) for i in (0, 1) for j in (0, 1)]
check('F(0,0) = 1', is_zero(corners[0] - 1))
check('F(0,1) = 1 - L_Z', is_zero(corners[1] - (1 - LZ)))
check('F(1,0) = 1 - L_Y', is_zero(corners[2] - (1 - LY)))
check('F(1,1) = 0', is_zero(corners[3]))
bil = ((1 - pA)*(1 - pB)*1 + pA*(1 - pB)*(1 - LY) + (1 - pA)*pB*(1 - LZ) + pA*pB*0)
check('F equals its bilinear interpolation of the corners', is_zero(F - bil))
check('1 - L_Y = (1-g)(1-x)', is_zero(1 - LY - (1 - g)*(1 - x)))
check('1 - L_Z = g(1-x)', is_zero(1 - LZ - g*(1 - x)))
# (1-s_A)(1-s_B) - (s_A s_B - m) = F
check('(1-s_A)(1-s_B) - (s_A s_B - m) = 1 - s_A - s_B + m',
      is_zero((1 - sA)*(1 - sB) - (sA*sB - m) - (1 - sA - sB + m)))

# (3) chart (P, Q) = (L_Y, L_Z): x = P + Q - 1, g = (1 - Q)/(2 - P - Q)
xPQ = P + Q - 1
gPQ = (1 - Q)/(2 - P - Q)
check('L_Y(g(P,Q), x(P,Q)) = P', is_zero(LY.subs({g: gPQ, x: xPQ}) - P))
check('L_Z(g(P,Q), x(P,Q)) = Q', is_zero(LZ.subs({g: gPQ, x: xPQ}) - Q))
check('L_Y + L_Z = 1 + x', is_zero(LY + LZ - 1 - x))
# g in (0,1) <=> Q < 1 and P < 1 when 2 - P - Q > 0:  1 - g = (1 - P)/(2 - P - Q)
check('1 - g(P,Q) = (1 - P)/(2 - P - Q)', is_zero(1 - gPQ - (1 - P)/(2 - P - Q)))

# (4) the fibre x = rho L_Y L_Z: Q = (1 - P)/(1 - rho P), dQ/dP = (rho - 1)/(1 - rho P)^2
Qc = (1 - P)/(1 - rho*P)
check('on Q = (1-P)/(1-rho P): P + Q - 1 = rho P Q', is_zero(P + Qc - 1 - rho*P*Qc))
check('dQ/dP = (rho - 1)/(1 - rho P)^2', is_zero(sp.diff(Qc, P) - (rho - 1)/(1 - rho*P)**2))
check('1 - Q = (1 - rho) P/(1 - rho P)  (so Q < 1 for rho < 1)',
      is_zero(1 - Qc - (1 - rho)*P/(1 - rho*P)))
# (5) Q(s_A) - s_B = (1 - s_A - s_B + rho s_A s_B)/(1 - rho s_A)
check('Q(s_A) - s_B = (1 - s_A - s_B + m)/(1 - rho s_A) with m = rho s_A s_B',
      is_zero(Qc.subs(P, sA) - sB - (1 - sA - sB + rho*sA*sB)/(1 - rho*sA)))

# (6) reconstruction: given P on the fibre, x = rho P Q, p_A = s_A/P, p_B = s_B/Q reproduce m
xr = rho*P*Qc
check('reconstruction reproduces m = rho s_A s_B',
      is_zero((sA/P)*(sB/Qc)*xr - rho*sA*sB))
check('reconstruction reproduces s_A, s_B (L_Y = P, L_Z = Q on the fibre)',
      is_zero(LY.subs({g: gPQ.subs(Q, Qc), x: xPQ.subs(Q, Qc)}) - P)
      and is_zero(LZ.subs({g: gPQ.subs(Q, Qc), x: xPQ.subs(Q, Qc)}) - Qc))

# (7) exactness of the hypotheses: the two points in the write-up satisfy the other inequalities
pt1 = dict(m=sp.Rational(142, 100), a=sp.Rational(12, 10), b=sp.Rational(12, 10))
D1 = pt1['a']*pt1['b'] - pt1['m']
check('point (m, s_A, s_B) = (1.42, 1.2, 1.2): 0 < s_A s_B - m < (1-s_A)(1-s_B), s_A > 1',
      0 < D1 < (1 - pt1['a'])*(1 - pt1['b']) and pt1['a'] > 1)

summary()
