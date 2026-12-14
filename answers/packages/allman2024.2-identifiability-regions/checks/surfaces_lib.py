"""The hypersurfaces of Theorem 1 (docs/paper.md), in the coordinates (alpha, beta, tau, sX, sY, sZ):
the factors of the resultants in P of pairs of edge polynomials that involve alpha or beta, the fold
disc_P(Kc), the edge polynomials at the ends P = sY and P = PZ of the interval, and the empty
interval 1 - sY - sZ + tau sY sZ = 0."""
import sys
import sympy as sp

sys.path.insert(0, __import__('os').path.dirname(__file__))
from triangle import al, be, ta, P, sX_ as sX, N1, N2, H1, H2, KC

sY, sZ = sp.symbols('s_Y s_Z')
EDGES = dict(n1=N1, n2=N2, H1q=H1, H2q=H2, Kc=KC)


def _factors(expr):
    return [f for f, m in sp.factor_list(sp.expand(expr))[1] if f.free_symbols & {al, be}]


def candidates():
    out = {}
    for A, B, name in [('n1', 'n2', 'S00'), ('n1', 'H2q', 'S01'), ('n2', 'H1q', 'S10'), ('H1q', 'H2q', 'S11')]:
        for i, f in enumerate(_factors(sp.resultant(EDGES[A], EDGES[B], P))):
            out[f'{name}.{i}'] = f
    out['fold'] = sp.expand(sp.discriminant(KC, P))
    for e in ['n1', 'n2', 'H1q', 'H2q']:
        for i, f in enumerate(_factors(sp.resultant(KC, EDGES[e], P))):
            out[f'K{e}.{i}'] = f
    PZ = (1 - sZ)/(1 - ta*sZ)
    for e, f in EDGES.items():
        out[f'EY.{e}'] = sp.expand(f.subs(P, sY))
        out[f'EZ.{e}'] = sp.expand(sp.numer(sp.together(f.subs(P, PZ))))
    out['EYZ'] = sp.expand(1 - sY - sZ + ta*sY*sZ)
    return out
