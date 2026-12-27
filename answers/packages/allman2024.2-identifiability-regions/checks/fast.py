"""Floating-point version of the test of Lemma 3.1 (for sampling; the exact test is triangle.py).

The six constraints are polynomials in P of degree at most 3 whose coefficients are linear in
(alpha, beta) and s_X; their sign pattern is constant between consecutive real roots, so testing
the midpoints of the cells and the roots themselves decides the existence of an admissible P."""
import mpmath as mp
import numpy as np
from numpy.polynomial import polynomial as Pn

mp.mp.dps = 40
PRECISE = False   # set True for 40-digit root finding (slower, for the boundary sampling)


def coefficients(a, b, t, sX):
    """Coefficients (lowest degree first) of Den, n1, n2, -H1, -H2, Kc in P (40-digit mpf when
    PRECISE, so that thin cells near P = 0 or 1 are resolved)."""
    if PRECISE:
        a, b, t, sX = (mp.mpf(v) for v in (a, b, t, sX))
    Den = [b - 1, a - b, -(a - 1)*t]
    n1 = [2 - 2*b, -4*t - a + 3*b*t + 2*b, 2*t*t + 2*a*t - 4*b*t, -a*t*t + b*t]
    n2 = [2 - b, -2*t - 2*a + b, 3*a*t, -a*t]
    mH1 = [-(2 - 2*b), -(-t - 1 - a + 3*b), -(a*t - b)]
    mH2 = [-(1 - b), -(1 - t - a + b), -(-t + 2*a*t - a)]
    Kc = [-sX*Den[0], (1 - t) - sX*Den[1], -(1 - t) - sX*Den[2]]
    if PRECISE:
        return [list(c) for c in (Den, n1, n2, mH1, mH2, Kc)]
    return [np.array(c, float) for c in (Den, n1, n2, mH1, mH2, Kc)]


STRICT = (True, True, True, False, False, True)


def _admissible_mp(polys, lo, hi):
    lo, hi = mp.mpf(lo), mp.mpf(hi)
    polys = [[mp.mpf(c) for c in p] for p in polys]
    pts = [lo, hi]
    for p in polys:
        q = list(p)
        while len(q) > 1 and q[-1] == 0:
            q.pop()
        if len(q) > 1:
            for r in mp.polyroots(q[::-1], maxsteps=200, extraprec=200):
                if abs(mp.im(r)) < mp.mpf(10)**-30 and lo < mp.re(r) < hi:
                    pts.append(mp.re(r))
    pts = sorted(pts)
    tests = [(u + v)/2 for u, v in zip(pts, pts[1:]) if v > u] + pts[1:-1]
    eps = mp.mpf(10)**-30
    for P in tests:
        vals = [mp.polyval(p[::-1], P) for p in polys]
        if all((v > eps) if s else (v >= -eps) for v, s in zip(vals, STRICT)):
            return True
    return False


def admissible(polys, lo, hi, eps=1e-12):
    if PRECISE:
        return _admissible_mp(polys, lo, hi)
    pts = [lo, hi]
    for p in polys:
        q = np.trim_zeros(p, 'b')
        if len(q) > 1:
            for r in Pn.polyroots(q):
                if abs(r.imag) < 1e-12 and lo < r.real < hi:
                    pts.append(r.real)
    pts = sorted(pts)
    tests = [(u + v)/2 for u, v in zip(pts, pts[1:]) if v - u > 1e-15] + pts[1:-1]
    for P in tests:
        vals = [Pn.polyval(P, p) for p in polys]
        if all((v > eps) if s else (v >= -eps) for v, s in zip(vals, STRICT)):
            return True
    return False


def in_image(a, b, t, sX, sY, sZ):
    """(alpha, beta, tau, s_X, s_Y, s_Z) in I_X."""
    if not (0 < t < 1 and sX > 0 and sY > 0 and 0 < sZ < 1):
        return False
    lo, hi = sY, (1 - sZ)/(1 - t*sZ)
    if not lo < hi:
        return False
    return admissible(coefficients(a, b, t, sX), lo, hi)


def in_R(a, b, t):
    """(alpha, beta, tau) in the ratio set R (no stem bounds)."""
    if not 0 < t < 1:
        return False
    return admissible(coefficients(a, b, t, 0.0)[:5], 0.0, 1.0)


def forward(theta):
    g, x, h1, h2, pX, pY, pZ = theta
    c = g*(1 - g); u = g*g*h1; v = (1 - g)**2*h2
    K = u + v + c*(3 - x); LY = g + (1 - g)*x; LZ = 1 - g + g*x
    return (pX*K, pY*LY, pZ*LZ, pX*pY*(u + x*v + 2*c), pX*pZ*(x*u + v + 2*c), pY*pZ*x)


def to_ratios(d):
    sX, sY, sZ, mXY, mXZ, mYZ = d
    return (mXY/(sX*sY), mXZ/(sX*sZ), mYZ/(sY*sZ), sX, sY, sZ)


def relabel(d, h):
    sX, sY, sZ, mXY, mXZ, mYZ = d
    return {'X': (sX, sY, sZ, mXY, mXZ, mYZ), 'Y': (sY, sX, sZ, mXY, mYZ, mXZ),
            'Z': (sZ, sX, sY, mXZ, mYZ, mXY)}[h]


def placements(d):
    return [h for h in 'XYZ' if in_image(*to_ratios(relabel(d, h)))]
