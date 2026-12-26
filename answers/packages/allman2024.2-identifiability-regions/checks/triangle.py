"""Exact reference implementation for the 3-cycle whose three blocks have at least two taxa.

Coordinates of a data point, for blocks X, Y, Z:
    d = (s_X, s_Y, s_Z, m_XY, m_XZ, m_YZ),
three times the minor quartet concordance factors of Allman, Banos, Garrote-Lopez and Rhodes
(2024), Proposition 12. Placement X (hybrid node above block X, inheritance gamma from the node of
block Y) has parameters theta = (gamma, x, h1, h2, pX, pY, pZ) with gamma, x, pX, pY, pZ in (0,1)
and h1, h2 in (0,1], and

    s_X = pX K, s_Y = pY L_Y, s_Z = pZ L_Z, m_XY = pX pY M_XY, m_XZ = pX pZ M_XZ, m_YZ = pY pZ x,
    K = u + v + c(3 - x), L_Y = gamma + (1-gamma) x, L_Z = 1 - gamma + gamma x,
    M_XY = u + x v + 2c, M_XZ = x u + v + 2c,  c = gamma(1-gamma), u = gamma^2 h1, v = (1-gamma)^2 h2.

The image of placement X is decided exactly through the chart of docs/paper.md, Section 3: the
fibre over d is the set of P in (s_Y, P_Z) at which six polynomials in P, each linear in the ratios
(alpha, beta), have prescribed signs.
"""
from fractions import Fraction
import sympy as sp

al, be, ta, P = sp.symbols('alpha beta tau P')
sX_, sY_, sZ_ = sp.symbols('s_X s_Y s_Z')

PHI = 1 - 2*ta*P + ta*P**2
DEN = sp.expand((be - 1)*(1 - P) + P*(al - 1)*(1 - ta*P))
N1 = sp.expand(2*P**2*ta**2 - 4*P*ta + 2 + al*(-P**3*ta**2 + 2*P**2*ta - P)
               + be*(P**3*ta - 4*P**2*ta + 3*P*ta + 2*P - 2))
N2 = sp.expand(2 - 2*P*ta + al*(-P**3*ta + 3*P**2*ta - 2*P) + be*(P - 1))
H1 = sp.expand(2 - P*ta - P + al*(P**2*ta - P) + be*(-P**2 + 3*P - 2))
H2 = sp.expand(1 + P - P*ta - P**2*ta + al*(2*P**2*ta - P**2 - P) + be*(P - 1))
KC = sp.expand(P*(1 - P)*(1 - ta) - sX_*DEN)

# the six constraints of the fibre: (polynomial, strict) with the sign condition poly > 0
# (strict) or poly >= 0 (not strict)
CONSTRAINTS = [(DEN, True), (N1, True), (N2, True), (-H1, False), (-H2, False), (KC, True)]


def forward(theta):
    """Placement X's data point d for parameters theta (exact if the entries are exact)."""
    g, x, h1, h2, pX, pY, pZ = theta
    c = g*(1 - g); u = g*g*h1; v = (1 - g)**2*h2
    K = u + v + c*(3 - x); LY = g + (1 - g)*x; LZ = 1 - g + g*x
    MXY = u + x*v + 2*c; MXZ = x*u + v + 2*c
    return (pX*K, pY*LY, pZ*LZ, pX*pY*MXY, pX*pZ*MXZ, pY*pZ*x)


def ratios(d):
    sX, sY, sZ, mXY, mXZ, mYZ = d
    return mXY/(sX*sY), mXZ/(sX*sZ), mYZ/(sY*sZ)


def chart(Pv, tv, a, b, sX, sY, sZ):
    """The parameters at the point P of the fibre (docs/paper.md, Lemma 3.1)."""
    x = tv*Pv*(1 - Pv)/(1 - tv*Pv)
    g = Pv*(1 - tv)/(1 - 2*tv*Pv + tv*Pv**2)
    den = DEN.subs({P: Pv, ta: tv, al: a, be: b})
    h1 = (1 - Pv)*N1.subs({P: Pv, ta: tv, al: a, be: b})/(Pv*(1 - tv)*den)
    h2 = Pv*(1 - tv)*N2.subs({P: Pv, ta: tv, al: a, be: b})/((1 - Pv)*(1 - tv*Pv)*den)
    K = Pv*(1 - Pv)*(1 - tv)/den
    LZ = (1 - Pv)/(1 - tv*Pv)
    return (g, x, h1, h2, sX/K, sY/Pv, sZ/LZ)


def _q(v):
    """An exact rational from an int, a Fraction, a decimal string or a SymPy rational."""
    if isinstance(v, sp.Rational):
        return v
    if isinstance(v, sp.Basic):
        raise ValueError(f'not an exact rational: {v}')
    f = Fraction(v) if not isinstance(v, float) else Fraction(str(v))
    return sp.Rational(f.numerator, f.denominator)


def fibre_X(d):
    """The admissible P of placement X over the exact data point d, as a list of
    ('cell', left, right, sample) and ('point', left, right, sample) items; empty if d is not in
    the image of placement X. Exact: simultaneous real-root isolation with rational endpoints."""
    d = [_q(v) for v in d]
    sX, sY, sZ, mXY, mXZ, mYZ = d
    if min(d) <= 0:
        return []
    a, b, t = mXY/(sX*sY), mXZ/(sX*sZ), mYZ/(sY*sZ)
    if not (0 < t < 1) or sZ >= 1:
        return []
    lo, hi = sY, (1 - sZ)/(1 - t*sZ)
    if not lo < hi:
        return []
    subs = {al: a, be: b, ta: t, sX_: sX}
    polys = [(sp.Poly(sp.expand(c.subs(subs)), P), s) for c, s in CONSTRAINTS]
    for p, s in polys:
        if p.is_zero:
            if s:
                return []
    aug = [p.as_expr() for p, s in polys if p.degree() > 0] + [P - lo, P - hi]
    nonconst = [i for i, (p, s) in enumerate(polys) if p.degree() > 0]
    ivs = sp.intervals(aug, eps=sp.Rational(1, 10**12), strict=True)
    k_lo, k_hi = len(aug) - 2, len(aug) - 1
    roots = []
    for (l, r), van in ivs:
        if k_lo in van or k_hi in van:
            continue
        if r <= lo or l >= hi:
            continue
        if not (lo < l and r < hi):
            raise ArithmeticError('root isolation did not separate the interval endpoints')
        roots.append((l, r, {nonconst[i] for i in van}))
    roots.sort()

    def ok(signs):
        return all(sg > 0 if s else sg >= 0 for sg, (p, s) in zip(signs, polys))

    out = []
    edges = [(lo, lo, set())] + roots + [(hi, hi, set())]
    for (l1, r1, _), (l2, r2, _) in zip(edges, edges[1:]):
        smp = (r1 + l2)/2
        if ok([sp.sign(p.eval(smp)) for p, s in polys]):
            out.append(('cell', r1, l2, smp))
    for l, r, van in roots:
        smp = (l + r)/2
        signs = [0 if i in van else sp.sign(p.eval(smp)) for i, (p, s) in enumerate(polys)]
        if ok(signs):
            out.append(('point', l, r, smp))
    return out


def relabel(d, hybrid):
    """The data point seen from placement `hybrid` in {'X','Y','Z'}: the coordinates permuted so
    that the hybrid block plays X (the image of placement Y is the image of placement X with the
    labels X and Y exchanged; the two non-hybrid blocks are symmetric)."""
    sX, sY, sZ, mXY, mXZ, mYZ = d
    if hybrid == 'X':
        return (sX, sY, sZ, mXY, mXZ, mYZ)
    if hybrid == 'Y':
        return (sY, sX, sZ, mXY, mYZ, mXZ)
    if hybrid == 'Z':
        return (sZ, sX, sY, mXZ, mYZ, mXY)
    raise ValueError(hybrid)


def placements(d):
    """The placements of the hybrid node whose image contains the exact data point d."""
    return [h for h in 'XYZ' if fibre_X(relabel(d, h))]


def identifiable(theta, hybrid='X'):
    """Whether the hybrid node is identifiable at parameters theta of placement `hybrid`."""
    d = forward(theta)
    if hybrid != 'X':
        raise ValueError('give parameters of placement X; relabel the blocks for the others')
    return placements(d) == ['X']
