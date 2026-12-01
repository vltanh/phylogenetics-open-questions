#!/usr/bin/env python3
"""Independent symbolic and quadrature checks for the general-weight extension.

Requires SymPy and mpmath. Symbolic equalities and exact finite-law checks are
reported separately from high-precision numerical quadrature. None substitutes
for the general paper proof or claims Lean elaboration.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from pathlib import Path
import json
import sympy as sp
import mpmath as mp

exact = {}
def check(name, condition):
    assert condition, name
    exact[name] = exact.get(name, 0) + 1

def equality(name, left, right):
    check(name, sp.simplify(left - right) == 0)

t, f, k = sp.symbols('t f k', positive=True)
c_lap = (sp.integrate(t * sp.exp(-k*t), (t, 0, f)) +
         f * sp.integrate(sp.exp(-k*t), (t, f, sp.oo)))
b_lap = (sp.integrate(sp.exp(-k*t), (t, f, sp.oo)) -
         sp.exp(2*f) * sp.integrate(sp.exp(-(k+2)*t), (t, f, sp.oo))) / 2
equality('density_laplace', c_lap, (1-sp.exp(-k*f))/k**2)
equality('density_laplace', b_lap, sp.exp(-k*f)/(k*(k+2)))
equality('density_normalization_integrals', (c_lap+3*b_lap).subs(k, 1), 1)
equality('density_normalization_integrals', c_lap.subs(k, 1), 1-sp.exp(-f))

def topology(eta):
    return ((1+2*eta)/3, (1-eta)/3, (1-eta)/3)

for c, b, h in [
    (t*sp.exp(-t), sp.Integer(0), sp.Integer(1)),
    (f*sp.exp(-t), sp.exp(-t)*(1-sp.exp(-2*(t-f)))/2,
     f/(f+sp.Rational(3, 2)*(1-sp.exp(-2*(t-f))))),
]:
    D = c+3*b
    for mass, expected in zip((c+b, b, b), topology(h)):
        equality('pointwise_density_normalization', mass, D*expected)

den = f+sp.Rational(3, 2)*(1-sp.exp(-2*(t-f)))
h = f/den
equality('tail_contrast_derivative', sp.diff(h, t),
         -3*f*sp.exp(-2*(t-f))/den**2)
equality('strict_contrast_floor', h-f/(f+sp.Rational(3, 2)),
         sp.Rational(3, 2)*f*sp.exp(-2*(t-f))/(den*(f+sp.Rational(3, 2))))
u = sp.symbols('u', positive=True)
equality('short_cutoff_normalizer', sp.integrate(t*sp.exp(-t), (t, 0, u)),
         1-(u+1)*sp.exp(-u))
tail_c = f*sp.integrate(sp.exp(-t), (t, f, sp.oo))
tail_b = b_lap.subs(k, 1)
equality('tail_cutoff', tail_c, f*sp.exp(-f))
equality('tail_cutoff', tail_b, sp.exp(-f)/3)
equality('tail_cutoff', tail_c/(tail_c+3*tail_b), f/(f+1))

def gap(a, p, q, eta):
    C = a*a+sp.Rational(2, 3)*a*(1-a)*(2*p+q)
    D = (p-q)*(sp.Rational(2, 3)*a*(1-a)+(1-a)**2*(p+q))
    return C*eta+D

tau, r = sp.symbols('tau r', real=True)
a = 3/(2+tau+r)
num = sp.fraction(sp.together(gap(a, 0, 1, tau)))[0]
remainder = sp.rem(num, r*r-(1+7*tau+tau*tau), r)
check('sharp_channel_symbolic', sp.expand(remainder) == 0)
equality('sharp_channel_symbolic', gap(a, 0, 0, tau), a*a*tau)

# Independent two-copy covariance identity over exact finite probability laws.
# This checks the integral association algebra with a different expansion from
# the single-integral Lean proof.
descending = [tuple(map(Q, reversed(x))) for x in
              combinations_with_replacement(range(4), 3)]
for raw in [(1, 1, 1), (1, 2, 3), (3, 1, 2)]:
    p = tuple(Q(x, sum(raw)) for x in raw)
    for w, d in product(descending, repeat=2):
        Ew = sum(p[i]*w[i] for i in range(3))
        Ed = sum(p[i]*d[i] for i in range(3))
        Ewd = sum(p[i]*w[i]*d[i] for i in range(3))
        pair = sum(p[i]*p[j]*(w[i]-w[j])*(d[i]-d[j])
                   for i in range(3) for j in range(3))/2
        check('finite_association', Ewd-Ew*Ed == pair and pair >= 0)

mp.mp.dps = 60
tolerance = mp.mpf('1e-40')
rows = []
for F in [mp.mpf('0.2'), mp.log(2), mp.mpf(2)]:
    L, eps = mp.log(2), mp.mpf('0.1')
    noise = [(mp.mpf('0.2'), mp.mpf(0), mp.mpf(-2)),
             (mp.mpf('0.3'), mp.mpf('0.3'), mp.mpf(1)),
             (mp.mpf('0.5'), mp.mpf(3), mp.mpf(-5))]
    noise_weight = lambda x: sum(p*mp.exp(-max(eps, A*(L+2*x)+B))
                                 for p, A, B in noise)
    cuts = [F, F/2]
    cuts += [(eps-B-A*L)/(2*A) for _, A, B in noise
             if A > 0 and eps-B-A*L > 0]
    intervals = [mp.mpf(0)] + sorted(set(cuts)) + [mp.inf]
    weights = [
        ('exponential', lambda x: mp.exp(-2*x), True),
        ('reciprocal', lambda x: 1/(1+x), True),
        ('short_cutoff', lambda x: int(x <= F/2), True),
        ('clipped_noisy_length', noise_weight, True),
        ('increasing_tail_cutoff', lambda x: int(x >= F), False),
    ]
    def c(x):
        return mp.exp(-x)*min(x, F)
    def b(x):
        return mp.exp(-x)*(1-mp.exp(-2*max(x-F, 0)))/2
    theta = 1-mp.exp(-F)
    for name, w, decreasing in weights:
        C = mp.quad(lambda x: w(x)*c(x), intervals)
        B = mp.quad(lambda x: w(x)*b(x), intervals)
        Z = C+3*B
        eta = C/Z
        assert Z > 0 and eta >= F/(F+mp.mpf('1.5'))-tolerance
        assert eta <= 1+tolerance
        if decreasing:
            assert eta >= theta-tolerance
        if name == 'short_cutoff':
            assert abs(eta-1) < tolerance
            assert abs(Z-(1-(F/2+1)*mp.exp(-F/2))) < tolerance
        if name == 'increasing_tail_cutoff':
            assert abs(eta-F/(F+1)) < tolerance and eta < theta
            Tau = (eta+theta)/2
            A = 3/(2+Tau+mp.sqrt(1+7*Tau+Tau*Tau))
            assert mp.mpf('0.5') < A < 1
            # Literal score matrix, not the affine gap implementation.
            def score(m):
                bias = (0, 1, 0)
                return [sum(m[j]*(A*int(i == j)+(1-A)*bias[i])**2
                            for j in range(3)) for i in range(3)]
            support = score(topology(theta))
            weighted = score((C+B, B, B))
            assert support[0] > max(support[1:])
            assert weighted[1] > weighted[0] > weighted[2]
        rows.append({'f': mp.nstr(F, 20), 'weight': name,
                     'normalizer': mp.nstr(Z, 20), 'contrast': mp.nstr(eta, 20),
                     'ordinary_contrast': mp.nstr(theta, 20),
                     'nonincreasing': decreasing})

report = {
    'status': 'passed', 'exact_checks': exact, 'exact_total': sum(exact.values()),
    'quadrature_cases': len(rows), 'decimal_precision': mp.mp.dps,
    'quadrature_comparison_tolerance': str(tolerance),
    'quadrature_results': rows,
    'proof_status': 'Symbolic and finite exact checks plus numerical cross-checks; '
                    'no Lean compilation or kernel verification.',
}
output = json.dumps(report, indent=2)+'\n'
Path(__file__).with_name('weighting-verification.json').write_text(output)
print(output)
