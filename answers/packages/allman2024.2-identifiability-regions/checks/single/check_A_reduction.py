"""Exact checks for the reduction lemmas of Theorem 6 (hybrid above A, B at the gamma node).

  s_A = p_A K, s_B = p_B L, m = p_A p_B M,  K = u + v + c(3-x), L = L_Y, M = M_XY.
"""
import sympy as sp
from common import (g, x, u, v, rho, L, c, K, LY, MXY, x_of_gL, K1, K2, gU, nU, q, check,
                    is_zero, summary)

r = sp.symbols('r', real=True)
M = MXY

# Lemma 5.2: x < M/K < 1
check('M - K = -(1-x)(v + c)', is_zero(M - K + (1 - x)*(v + c)))
check('M - xK = (1-x)(u + c(2-x))', is_zero(M - x*K - (1 - x)*(u + c*(2 - x))))

# Lemma 5.3: G = M - rK is constant along d = (r - x, 1 - r) and K grows at rate 1 - x
G = M - r*K
dG = sp.diff(G, u)*(r - x) + sp.diff(G, v)*(1 - r)
dK = sp.diff(K, u)*(r - x) + sp.diff(K, v)*(1 - r)
check('dG along d = 0', is_zero(dG))
check('dK along d = 1 - x', is_zero(dK - (1 - x)))
check('dG/du = 1 - r, dG/dv = x - r', is_zero(sp.diff(G, u) - (1 - r)) and is_zero(sp.diff(G, v) - (x - r)))

# Lemma 5.4: values at the crossings of {G = 0} with v = (1-g)^2 and with u = g^2
u2 = sp.solve(sp.Eq(G.subs(v, (1 - g)**2), 0), u)[0]
Kexit2 = K.subs({v: (1 - g)**2, u: u2})
check('K on {v = (1-g)^2, G = 0} = (1-g)(1-x)/(1-r)', is_zero(Kexit2 - (1 - g)*(1 - x)/(1 - r)))
v1 = sp.solve(sp.Eq(G.subs(u, g**2), 0), v)[0]
Kexit1 = K.subs({u: g**2, v: v1})
check('K on {u = g^2, G = 0} = g(1-x)(2-L_Y)/(r-x)', is_zero(Kexit1 - g*(1 - x)*(2 - LY)/(r - x)))

# chart (g, L): with r = rho L, x = (L-g)/(1-g)
sub = {x: x_of_gL}
check('L_Y(g, x(g,L)) = L', is_zero(LY.subs(sub) - L))
check('K2 = (1-L)/(1-rho L)', is_zero((Kexit2.subs(r, rho*L)).subs(sub) - K2))
check('K1 = g(1-L)(2-L)/(g(1-rho L) - (1-rho)L)', is_zero((Kexit1.subs(r, rho*L)).subs(sub) - K1))
check('(1-g)(rho L - x) = g(1-rho L) - (1-rho)L', is_zero(((1 - g)*(rho*L - x)).subs(sub) - (g*(1 - rho*L) - (1 - rho)*L)))

# vertex values of the rectangle (u, v) in [0, g^2] x [0, (1-g)^2]
V = {'00': (0, 0), '10': (g**2, 0), '01': (0, (1 - g)**2), '11': (g**2, (1 - g)**2)}
KV = {k: K.subs({u: a, v: b}).subs(sub) for k, (a, b) in V.items()}
MV = {k: M.subs({u: a, v: b}).subs(sub) for k, (a, b) in V.items()}
check('K(V10) = g(3 - g - L)', is_zero(KV['10'] - g*(3 - g - L)))
check('K(V01) = 1 + g - g^2 - g L', is_zero(KV['01'] - (1 + g - g**2 - g*L)))
check('K(V11) = 1 + g(1-L)', is_zero(KV['11'] - (1 + g*(1 - L))))
check('M(V10) = g(2-g)', is_zero(MV['10'] - g*(2 - g)))

# feasibility: G(V10) > 0 <=> g < gU ; G(V01) < 0 <=> q > 0
GV10 = MV['10'] - rho*L*KV['10']
check('G(V10) = g (1 - rho L)(gU - g)', is_zero(GV10 - g*(1 - rho*L)*(gU - g)))
GV01 = MV['01'] - rho*L*KV['01']
check('G(V01) = -q', is_zero(GV01 + q))
check('1 + g - g^2 - gL = 1 - g + g(2 - g - L)  (> 0 on 0 < g < L < 1)',
      is_zero(1 + g - g**2 - g*L - (1 - g + g*(2 - g - L))))

# slopes: sigma10 - sigma11 = (1-g)(1-L)(2-L)/((3-g-L)(1+g-gL))
s10 = MV['10']/KV['10']
s11 = MV['11']/KV['11']
check('sigma10 = (2-g)/(3-g-L)', is_zero(s10 - (2 - g)/(3 - g - L)))
check('sigma11 = (L + g - gL)/(1 + g - gL)', is_zero(s11 - (L + g - g*L)/(1 + g - g*L)))
check('sigma10 - sigma11 = (1-g)(1-L)(2-L)/((3-g-L)(1+g-gL))',
      is_zero(s10 - s11 - (1 - g)*(1 - L)*(2 - L)/((3 - g - L)*(1 + g - g*L))))
s01 = MV['01']/KV['01']
check('sigma01 = (L+g)(1-g)/(1 + g - g^2 - gL)', is_zero(s01 - (L + g)*(1 - g)/(1 + g - g**2 - g*L)))
check('sigma10 - sigma01 = (1-L)(1 + (1-g)(1-g-L))/((3-g-L)(1+g-g^2-gL))',
      is_zero(s10 - s01 - (1 - L)*(1 + (1 - g)*(1 - g - L))/((3 - g - L)*(1 + g - g**2 - g*L))))
check('q = K(V01) (rho L - sigma01)', is_zero(q - KV['01']*(rho*L - s01)))

# Lemma 5.6: K1 - K2 = (1-L)[g(1-L)(1-rho L) - (rho-1)L] / ((1-rho L) D1)
D1 = g*(1 - rho*L) - (1 - rho)*L
check('K1 - K2 = (1-L)(g(1-L)(1-rho L) - (rho-1)L)/((1-rho L) D1)',
      is_zero(K1 - K2 - (1 - L)*(g*(1 - L)*(1 - rho*L) - (rho - 1)*L)/((1 - rho*L)*D1)))

# Lemma 5.6: monotonicity
check('dK1/dg = (rho-1) L (1-L)(2-L)/D1^2', is_zero(sp.diff(K1, g) - (rho - 1)*L*(1 - L)*(2 - L)/D1**2))
check('dK2/dL = (rho-1)/(1-rho L)^2', is_zero(sp.diff(K2, L) - (rho - 1)/(1 - rho*L)**2))

# q is a quadratic in g with leading coefficient 1 - rho L and q(0) = -(1-rho)L
check('q(g=0) = -(1-rho)L', is_zero(q.subs(g, 0) + (1 - rho)*L))
check('coefficient of g^2 in q is 1 - rho L', is_zero(sp.Poly(q, g).coeff_monomial(g**2) - (1 - rho*L)))

# The B-at-Z placement is the image of the B-at-Y placement under g <-> 1-g, h1 <-> h2
from common import h1, h2, LZ, MXZ
uu, vv = g**2*h1, (1 - g)**2*h2
swap = {g: 1 - g, h1: h2, h2: h1}
check('swap g<->1-g, h1<->h2 maps (K, L_Y, M_XY) to (K, L_Z, M_XZ)',
      is_zero(K.subs({u: uu, v: vv}).subs(swap, simultaneous=True) - K.subs({u: uu, v: vv}))
      and is_zero(LY.subs(swap, simultaneous=True) - LZ)
      and is_zero(MXY.subs({u: uu, v: vv}).subs(swap, simultaneous=True) - MXZ.subs({u: uu, v: vv})))

summary()
