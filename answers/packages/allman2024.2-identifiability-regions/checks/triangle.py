"""Exact placement tests for a phylogenetic triangle.

When each block supplies a pair, d = (s_X, s_Y, s_Z, m_XY, m_XZ, m_YZ).
These coordinates are three times the repeated quartet concordance factors
of Allman, Baños, Garrote-Lopez and Rhodes (2024), Proposition 36(a).
The hybrid node above X inherits from Y with probability gamma.
The tuple (gamma, x, h1, h2, pX, pY, pZ) has h1 and h2 in (0,1] and
the remaining entries in (0,1). Placement X gives

    s_X = pX K, s_Y = pY L_Y, s_Z = pZ L_Z, m_XY = pX pY M_XY, m_XZ = pX pZ M_XZ, m_YZ = pY pZ x,
    K = u + v + c(3 - x), L_Y = gamma + (1-gamma) x, L_Z = 1 - gamma + gamma x,
    M_XY = u + x v + 2c, M_XZ = x u + v + 2c,  c = gamma(1-gamma), u = gamma^2 h1, v = (1-gamma)^2 h2.

The bounded coordinate P is related to the odds r in the paper by P = r/(1+r).
Use allowed for stochastic points, strict to exclude all zero edge lengths and
closed to test limiting factors in the positive orthant with 0 < tau < 1.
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

# Entries carry the strictness flag for the allowed mode.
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
    """The parameters at the point P of the fibre."""
    x = tv*Pv*(1 - Pv)/(1 - tv*Pv)
    g = Pv*(1 - tv)/(1 - 2*tv*Pv + tv*Pv**2)
    den = DEN.subs({P: Pv, ta: tv, al: a, be: b})
    h1 = (1 - Pv)*N1.subs({P: Pv, ta: tv, al: a, be: b})/(Pv*(1 - tv)*den)
    h2 = Pv*(1 - tv)*N2.subs({P: Pv, ta: tv, al: a, be: b})/((1 - Pv)*(1 - tv*Pv)*den)
    K = Pv*(1 - Pv)*(1 - tv)/den
    LZ = (1 - Pv)/(1 - tv*Pv)
    return (g, x, h1, h2, sX/K, sY/Pv, sZ/LZ)


def _q(v):
    """Read exact fractions, integers and decimal strings."""
    if isinstance(v, sp.Rational):
        return v
    if not isinstance(v, (int, Fraction, str)) or isinstance(v, bool):
        raise ValueError(f'expected a rational or decimal string, got {v!r}')
    f = Fraction(v)
    return sp.Rational(f.numerator, f.denominator)


def _cells(subs, lo, hi, mode, stems):
    if mode not in ('allowed', 'strict', 'closed'):
        raise ValueError(mode)
    closed = mode == 'closed' and stems
    if hi < lo or (hi == lo and not closed):
        return []
    probes = CONSTRAINTS if stems else CONSTRAINTS[:-1]
    polys = [(sp.Poly(f.subs(subs), P, domain='QQ'),
              i == 0 or mode == 'strict' or (mode == 'allowed' and strict))
             for i, (f, strict) in enumerate(probes)]
    if any(p.is_zero and strict for p, strict in polys):
        return []

    def passes(v, vanishes=()):
        for i, (p, strict) in enumerate(polys):
            x = 0 if i in vanishes else p.eval(v)
            if x < 0 or (strict and x == 0):
                return False
        return True

    if hi == lo:
        return [('point', lo, lo, lo)] if passes(lo) else []
    indices = [i for i, (p, _) in enumerate(polys) if p.degree() > 0]
    augmented = [polys[i][0].as_expr() for i in indices] + [P - lo, P - hi]
    roots = []
    for (l, r), van in sp.intervals(augmented, strict=True, eps=sp.Rational(1, 10**10)):
        if len(indices) in van or len(indices) + 1 in van:
            continue
        if r <= lo or l >= hi:
            continue
        if not (lo < l <= r < hi):
            raise ArithmeticError('simultaneous root isolation failed to separate endpoints')
        roots.append((l, r, {indices[i] for i in van}))
    edges = [(lo, lo, set())] + sorted(roots) + [(hi, hi, set())]
    out = []
    for (_, right, _), (left, _, _) in zip(edges, edges[1:]):
        if not right < left:
            raise ArithmeticError('root isolators overlap')
        sample = (right + left)/2
        if passes(sample):
            out.append(('cell', right, left, sample))
    for l, r, van in (edges if closed else roots):
        if not passes((l+r)/2, van):
            continue
        if l == r:
            root = l
        else:
            p = polys[min(van)][0]
            root, = {x for x in p.real_roots(radicals=False) if l < x < r}
        out.append(('point', l, r, root))
    return out


def fibre_X(d, mode='allowed'):
    """Return accepted open-cell samples and isolated cuts for the bounded chart.

    A ('cell', l, r, sample) has l and r at rational edges of isolators.
    A ('point', l, r, root) gives the exact algebraic cut enclosed by [l,r].
    """
    d = tuple(map(_q, d))
    sX, sY, sZ, *_ = d
    if min(d) <= 0 or sY >= 1 or sZ >= 1:
        return []
    a, b, t = ratios(d)
    if not 0 < t < 1:
        return []
    return _cells({al: a, be: b, ta: t, sX_: sX},
                  sY, (1-sZ)/(1-t*sZ), mode, True)


def image_status(data):
    """Exact ambient topology of the X image at positive data."""
    d = tuple(map(_q, data))
    if min(d) <= 0:
        raise ValueError("expected positive data")
    product = ratios(d) == (1, 1, 1) and max(d[:3]) <= 1
    inside = bool(fibre_X(d, 'allowed'))
    interior = bool(fibre_X(d, 'strict'))
    closure = bool(product or fibre_X(d, 'closed'))
    return dict(attainable=inside, interior=interior, closure=closure,
                frontier=closure and not interior)


def relabel(d, hybrid):
    """Move the proposed hybrid block to the first position."""
    X, Y, Z, XY, XZ, YZ = d
    if hybrid == 'X':
        return (X, Y, Z, XY, XZ, YZ)
    if hybrid == 'Y':
        return (Y, X, Z, XY, YZ, XZ)
    if hybrid == 'Z':
        return (Z, Y, X, YZ, XZ, XY)
    raise ValueError(hybrid)


def placements(d, mode='allowed'):
    """Return the matching local placements in physical block order."""
    return [h for h in 'XYZ' if fibre_X(relabel(d, h), mode)]


def status(theta):
    """Return exact placement and relative parameter frontier information for X."""
    g, x, h, k, X, Y, Z = map(_q, theta)
    if not (all(0 < t < 1 for t in (g, x, X, Y, Z)) and 0 < h <= 1 and 0 < k <= 1):
        raise ValueError('parameters outside the stochastic domain')
    d = forward((g, x, h, k, X, Y, Z))
    return compare(d)


def compare(d):
    """Classify a stochastic data point of X."""
    exact = placements(d)
    if 'X' not in exact:
        raise ValueError('data outside the image of placement X')
    limiting = placements(d, 'closed')
    return dict(placements=exact, limiting=limiting, identifiable=exact == ['X'],
                frontier=exact == ['X'] and limiting != ['X'])


def identifiable(theta, hybrid='X'):
    if hybrid != 'X':
        raise ValueError('use parameters in the order of the chosen hybrid block')
    return status(theta)['identifiable']


def ratio_status(ratios_xyz):
    """Membership and frontier within 0 < tau < 1, with no stem constraints."""
    a, b, t = map(_q, ratios_xyz)
    if not 0 < t < 1:
        raise ValueError('the ratio frontier test uses 0 < tau < 1')
    s = {al: a, be: b, ta: t}
    lo, hi = sp.Integer(0), sp.Integer(1)
    inside = bool(_cells(s, lo, hi, 'allowed', False))
    end = (a == 1 and b >= 2-t) or (b == 1 and a >= 2-t)
    limiting = bool(end or _cells(s, lo, hi, 'closed', False))
    return dict(attainable=inside, limiting=limiting, frontier=limiting and not inside)


def one_singleton(data):
    """Use (m, A, B) in the order of the large blocks. Return local decisions."""
    m, A, B = map(_q, data)
    if min(m, A, B) <= 0:
        raise ValueError('expected positive data')
    r = m/(A*B)
    F = 1-A-B+m

    def I(a):
        return a*r*r-3*r+2

    def V(a, b):
        return (1-b)*(2-r*b*(3-b))-a*(1-r*b)**2

    def large(a, b):
        if r <= 1:
            return b < 1 and I(a) < 0 and F > 0
        return (b < 1 and r*a < 2-b and V(a, b) > 0 and
                (a <= 1 or (r*a)**2-(3*r-1)*a+1 < 0))

    images = {'S': r < 1 and A < 1 and B < 1 and F > 0, 'A': large(A, B), 'B': large(B, A)}
    labels = [name for name, ok in images.items() if ok]
    boundary = {
        'S': min(I(A), I(B)) == 0,
        'A': r > 1 and A < 1 and V(B, A) == 0,
        'B': r > 1 and B < 1 and V(A, B) == 0,
    }
    return dict(placements=labels, identifiable=len(labels) == 1,
                frontier=[name for name in labels if boundary[name]])


def two_singletons(s):
    """Classify the repeated entry for the only large block B."""
    s = _q(s)
    labels = []
    if 0 < s < 1:
        labels.extend(('S1', 'S2'))
    if 0 < s < sp.Rational(5, 4):
        labels.append('B')
    return dict(placements=labels, identifiable=labels == ['B'], frontier=s == 1)


if __name__ == '__main__':
    import argparse
    import json

    parser = argparse.ArgumentParser(description=__doc__)
    cases = parser.add_mutually_exclusive_group(required=True)
    cases.add_argument('--parameters', nargs=7, metavar=('g', 'x', 'h', 'k', 'pX', 'pY', 'pZ'))
    cases.add_argument('--data', nargs=6, metavar=('X', 'Y', 'Z', 'XY', 'XZ', 'YZ'))
    cases.add_argument('--image', nargs=6, metavar=('X', 'Y', 'Z', 'XY', 'XZ', 'YZ'))
    cases.add_argument('--ratios', nargs=3, metavar=('alpha', 'beta', 'tau'))
    cases.add_argument('--single', nargs=3, metavar=('m', 'A', 'B'))
    cases.add_argument('--double', metavar='B')
    given = vars(parser.parse_args())
    what, value = next((k, v) for k, v in given.items() if v is not None)
    try:
        answer = dict(parameters=status, data=compare, image=image_status,
                      ratios=ratio_status, single=one_singleton, double=two_singletons)[what](value)
    except (ValueError, ZeroDivisionError) as error:
        parser.error(str(error))
    print(json.dumps(answer))
