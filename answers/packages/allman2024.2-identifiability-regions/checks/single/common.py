"""Shared definitions for the singleton cases of the 3-cycle identifiability question.

Local parameterization (ABGR 2024, Prop. 12 and App. B), hybrid node above block X, hybrid edge
of inheritance g to the node above Y, of 1-g to the node above Z:
    c = g(1-g), u = g^2 h1, v = (1-g)^2 h2,
    K = u + v + c(3-x), L_Y = g + (1-g)x, L_Z = 1-g+gx, M_XY = u + x v + 2c, M_XZ = x u + v + 2c.
"""
import math
import sympy as sp

g, x, u, v, h1, h2, rho, L, t = sp.symbols('g x u v h1 h2 rho L t', real=True)
pA, pB, sA, sB, m = sp.symbols('p_A p_B s_A s_B m', real=True)

c = g*(1 - g)
K = u + v + c*(3 - x)
LY = g + (1 - g)*x
LZ = 1 - g + g*x
MXY = u + x*v + 2*c
MXZ = x*u + v + 2*c

# chart (g, L) with L = L_Y: x = (L - g)/(1 - g)
x_of_gL = (L - g)/(1 - g)

# frontier pieces, functions of (rho, L)
K2 = (1 - L)/(1 - rho*L)                                   # exit through h2 = 1
K1 = g*(1 - L)*(2 - L)/(g*(1 - rho*L) - (1 - rho)*L)        # exit through h1 = 1
nU = 2 - 3*rho*L + rho*L**2
gU = nU/(1 - rho*L)                                         # gamma on the ray through V10
q = (1 - rho*L)*g*(g - (1 - L)) - (1 - rho)*L               # q > 0  <=>  rho L > sigma01
KU = (1 - L)*nU/(1 - rho*L)**2                              # value on the face h1 = 1, h2 -> 0
f = rho*L**2 - (rho + 1)*L + 2 - rho                        # (2-L)/rho - K2 = f / (rho (1 - rho L))
gpoly = 2*rho*L**2 - (1 + 3*rho)*L + 2                      # gU - L = gpoly / (1 - rho L)

# data-coordinate polynomials of the boundary pieces (A = hybrid block)
P_I = m**2 - 3*m*sB + 2*sA*sB**2
P_II = 1 - sA - sB + m
P_III = m**2 - 3*m*sB + (1 + sA)*sB**2
P_IIIa = 2*m**2 - 3*m*sB + sA*sB**2
P_IV = m - sB*(2 - sB)
P_V = (sA - m)**2 - (1 - sB)*(2*sA - (3 - sB)*m)


def swapAB(e):
    return e.subs({sA: sB, sB: sA}, simultaneous=True)


results = []


def check(name, ok):
    ok = bool(ok)
    results.append((name, ok))
    print(('PASS ' if ok else 'FAIL ') + name)
    return ok


def is_zero(e):
    return sp.simplify(sp.together(sp.expand(e))) == 0


def summary():
    bad = [n for n, ok in results if not ok]
    print('-' * 60)
    print('%s: %d checks, %d failed' % ('ALL PASS' if not bad else 'FAIL', len(results), len(bad)))
    for n in bad:
        print('  failed:', n)


# ---------- floating point versions (used only by the numerical cross-checks) ----------

def L0f(r):
    return (2 - r)/(2*r)


def Lcf(r):
    return (r + 1 - math.sqrt((5*r - 1)*(r - 1)))/(2*r)


def Lmf(r):
    return (1 + 3*r - math.sqrt((9*r - 1)*(r - 1)))/(4*r)


def LU0f(r):
    return (3 - math.sqrt(9 - 8/r))/2


def c3f(r):
    return (3*r - 1 + math.sqrt((5*r - 1)*(r - 1)))/(2*r*r)


def kstar(r, s):
    """Exact frontier K*(rho, s_B) (float evaluation); None where the fibre is empty."""
    if s <= 0:
        raise ValueError
    if r <= 2/3:
        return None
    if r <= 1:
        if s >= 1:
            return None
        return min((3*r - 2)/r**2, (1 - s)/(1 - r*s))
    if s >= LU0f(r):
        return None
    return min(c3f(r), (2 - s)/r, (1 - s)*(2 - 3*r*s + r*s*s)/(1 - r*s)**2)


def in_imS(m_, a, b):
    """Theorem 5 (hybrid above the singleton)."""
    return m_ > 0 and 0 < a < 1 and 0 < a*b - m_ < (1 - a)*(1 - b)


def in_imA(m_, a, b):
    """Theorem 6 via the frontier: hybrid above A (first block)."""
    if not (m_ > 0 and a > 0 and b > 0):
        return False
    k = kstar(m_/(a*b), b)
    return k is not None and a < k


def in_imA_poly(m_, a, b):
    """Theorem 7: the same set by polynomial inequalities in the data."""
    if not (m_ > 0 and a > 0 and b > 0):
        return False
    if m_ < a*b:
        return a < 1 and 1 - a - b + m_ > 0 and m_*m_ - 3*m_*b + 2*a*b*b < 0
    c3 = (2*m_*m_ - 3*m_*b + a*b*b < 0) or (m_*m_ - 3*m_*b + (1 + a)*b*b < 0)
    V = (a - m_)**2 - (1 - b)*(2*a - (3 - b)*m_)
    return b < 1 and m_ < b*(2 - b) and V < 0 and c3


def theta_data_A(gg, xx, hh1, hh2, la, lb):
    """Data (m, s_A, s_B) of a hybrid above A with B at the gamma node."""
    cc = gg*(1 - gg); uu = gg*gg*hh1; vv = (1 - gg)**2*hh2
    KK = uu + vv + cc*(3 - xx); MM = uu + xx*vv + 2*cc; LL = gg + (1 - gg)*xx
    return la*lb*MM, la*KK, lb*LL
