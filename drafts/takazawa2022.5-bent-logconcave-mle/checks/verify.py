#!/usr/bin/env python3
"""Independent exact algebra checks and numerical illustration checks.

The Fraction-based checks and exponential enclosure are exact. Numerical
quadrature/optimization checks are explicitly separate and do not establish
the universal theorems or certify the approximate optimum.
"""
from fractions import Fraction as Q
from itertools import product
import json
import math
from pathlib import Path
import random
import mpmath as mp
import numpy as np
from scipy.optimize import minimize_scalar
from fit_bent import fit, segment_mass_gradient

ROOT = Path(__file__).resolve().parents[1]
COUNTS = {}

def check(name, predicate):
    if not predicate:
        raise AssertionError(name)
    COUNTS[name] = COUNTS.get(name, 0) + 1


def pair(k, a, b):
    return k*a+b <= 0 or a+k*b <= 0


def bent(k, sets):
    return all(pair(k, a, b) for i, si in enumerate(sets) for j, sj in enumerate(sets)
               if i != j for a in si for b in sj)


def oriented(k, sets, chosen):
    return all((a if i == chosen else k*a)+(b if j == chosen else k*b) <= 0
               for i, si in enumerate(sets) for j, sj in enumerate(sets)
               if i != j for a in si for b in sj)


def exp_enclosure(x, order=16):
    """Rational Taylor enclosure, negative arguments by reciprocal."""
    if x < 0:
        lo, hi = exp_enclosure(-x, order)
        return 1/hi, 1/lo
    subtotal = Q(1)
    term = Q(1)
    for n in range(1, order+1):
        term *= x/n
        subtotal += term
    first_tail = term*x/(order+1)
    ratio = x/(order+2)
    if ratio >= 1:
        raise ValueError('increase order')
    return subtotal, subtotal+first_tail/(1-ratio)


def exact_checks():
    vals = [Q(-3), Q(-1), Q(0), Q(1, 2), Q(2), Q(4)]
    for k in [Q(1), Q(5, 4), Q(2), Q(5)]:
        for n in range(2, 5):
            for a in product(vals, repeat=n):
                sets = [[x] for x in a]
                check('finite_orientation_identity', bent(k, sets) == any(oriented(k, sets, r) for r in range(n)))
        if k > 1:
            c = (k-1)/2
            check('nonconvexity', pair(k,k,-1) and pair(k,-1,k) and not pair(k,c,c))
    rng = random.Random(20261129)
    for _ in range(1500):
        k = rng.choice([Q(1), Q(3,2), Q(2), Q(7,3)])
        sets = [[rng.choice(vals) for _ in range(rng.randrange(4))] for _ in range(rng.randrange(2,8))]
        check('set_valued_orientation_identity', bent(k, sets) == any(oriented(k, sets, r) for r in range(len(sets))))
    for _ in range(2000):
        k = rng.choice([Q(1),Q(2),Q(3,2),Q(5)])
        s, t = Q(rng.randrange(1,9),7), Q(rng.randrange(1,9),5)
        c, x, y = [Q(rng.randrange(-9,10),3) for _ in range(3)]
        boundary = min((k*t*x+s*y)/(k*t+s),(t*x+k*s*y)/(t+k*s))
        check('source_secant_equivalence', (c >= boundary) == pair(k,(x-c)/s,(y-c)/t))
    for k in [Q(1),Q(3,2),Q(2),Q(7)]:
        delta = (k-1)/(k+1)
        for q, d, m in product([Q(-3,4),Q(0),Q(2,3)], [Q(0),Q(1,7),Q(2)], [Q(-2),Q(1)]):
            c = m-(delta+q)*d
            high, low = m+(1-q)*d,m-(1+q)*d
            check('minimum_origin', c == min((k*high+low)/(k+1),(high+k*low)/(k+1)))
            check('weighted_log_likelihood', ((1+q)*high+(1-q)*low)/2 == m)
            for s,t in product([Q(1,8),Q(1,3),Q(1)],repeat=2):
                x = c+(1+delta)*d*s
                y = c-(1-delta)*d*t
                check('full_radius_envelope_admissibility', c >= min((k*t*x+s*y)/(k*t+s),(t*x+k*s*y)/(t+k*s)))
    # A fully rational enclosure proving strict improvement in the source class.
    d = Q(1,48)
    p_lo,p_hi = exp_enclosure(d)
    c_lo,c_hi = exp_enclosure(-d/3)
    n_lo,n_hi = exp_enclosure(-d)
    z_lo = Q(3,4)/d*(p_lo+c_lo-2*n_hi)
    z_hi = Q(3,4)/d*(p_hi+c_hi-2*n_lo)
    check('exact_exponential_counterexample', Q(0) < z_lo <= z_hi < 2)
    certificate = {'kappa':'2','delta':'1/3','d':str(d),'exp_taylor_order':16,
                   'normalizer_lower':str(z_lo),'normalizer_upper':str(z_hi),
                   'strictly_below_uniform_normalizer':'2',
                   'verification':'exact Fraction arithmetic with a positive Taylor-tail bound'}
    (ROOT/'checks'/'strict-improvement-certificate.json').write_text(json.dumps(certificate,indent=2)+'\n')


def numerical_checks():
    mp.mp.dps=70
    def integrand(delta,q,d,t):
        return mp.exp((-delta-q+(1+delta)*t)*d)+mp.exp((-delta-q-(1-delta)*t)*d)
    def F(delta,q,d):
        return mp.quad(lambda t:integrand(delta,q,d,t),[0,1])
    def derivative(delta,q,d):
        ap=lambda t:-delta-q+(1+delta)*t
        am=lambda t:-delta-q-(1-delta)*t
        return mp.quad(lambda t:ap(t)*mp.exp(ap(t)*d)+am(t)*mp.exp(am(t)*d),[0,1])
    for delta in [mp.mpf(0),mp.mpf(1)/3,mp.mpf(4)/5]:
        for q in [mp.mpf(-3)/4,mp.mpf(-1)/10,mp.mpf(0),mp.mpf(1)/10,mp.mpf(3)/4]:
            check('normalizer_at_zero', abs(F(delta,q,0)-2)<mp.mpf('1e-60'))
            check('normalizer_derivative', abs(derivative(delta,q,0)+delta+2*q)<mp.mpf('1e-60'))
            for d in [mp.mpf(1)/30,mp.mpf(1)/3,mp.mpf(2)]:
                closed=(mp.exp((1-q)*d)-mp.exp((-delta-q)*d))/((1+delta)*d)
                closed+=(mp.exp((-delta-q)*d)-mp.exp((-1-q)*d))/((1-delta)*d)
                check('closed_form_against_quadrature', abs(F(delta,q,d)-closed)<mp.mpf('1e-60'))
                check('positive_second_derivative',mp.diff(lambda x:F(delta,q,x),d,2)>0)
            if delta+2*q>0:
                d=(delta+2*q)/16
                check('explicit_improvement_numerical',F(delta,q,d)<2)
            else:
                for d in [mp.mpf(1)/20,mp.mpf(1),mp.mpf(4)]:
                    check('zero_optimum_branch',F(delta,q,d)>=2)
    delta=mp.mpf(1)/3
    root=mp.findroot(lambda d:derivative(delta,0,d),(mp.mpf('.4'),mp.mpf('.6')))
    z=F(delta,0,root)
    illustration={'kappa':2,'equal_radii':1,'equal_weights':True,
                  'd_star':mp.nstr(root,55),'normalizer':mp.nstr(z,55),
                  'log_likelihood':mp.nstr(-mp.log(z),55),'gain_over_uniform':mp.nstr(mp.log(2/z),55),
                  'status':'high-precision illustration, not an interval root certificate'}
    (ROOT/'checks'/'two-mle-example.json').write_text(json.dumps(illustration,indent=2)+'\n')
    equal = fit([['A',1,1],['B',1,1]])
    check('convex_fits_find_both',len(equal['best_orientations_within_1e-7'])==2
          and equal['all_subproblems_converged'] and equal['global_comparison_complete'])
    for c in equal['candidates']:
        check('convex_fit_global_scalar_value',abs(c['log_likelihood']-float(-mp.log(z)))<1e-9)
        check('convex_fit_normalized',abs(c['mass']-1)<1e-10)
    for p in [.25,.45,.5,.55,.75]:
        r=fit([['A',1,p],['B',1,1-p]])
        expected = 'A' if p>.5 else 'B'
        if p!=.5:
            check('weighted_orientation',r['best_orientations_within_1e-7']==[expected])
    examples = [
        [['A',1,1],['B',2,1]],
        [['A',.5,1],['A',1,1],['B',.7,2],['C',1.3,1]],
        [['A',.2,1],['A',1.1,3],['B',.3,1],['B',.9,2],['C',.4,2],['D',1.4,1]],
        [['A',.4,1],['A',1.1,2],['A',1.7,1]],
    ]
    for obs in examples:
        r=fit(obs)
        check('larger_sample_fit',r['all_subproblems_converged'] and r['global_comparison_complete']
              and all(c['optimizer_success'] and c['minimum_constraint_slack']>-1e-6
                                      and abs(c['mass']-1)<1e-9 for c in r['candidates']))
    # Analytic segment gradients checked against independent central differences.
    for left,right in [(-2,-2),(-2,-1.9999),(-1,1),(.2,-1.4)]:
        value,ga,gb=segment_mass_gradient(.7,left,right)
        eps=1e-6
        a=(segment_mass_gradient(.7,left+eps,right)[0]-segment_mass_gradient(.7,left-eps,right)[0])/(2*eps)
        b=(segment_mass_gradient(.7,left,right+eps)[0]-segment_mass_gradient(.7,left,right-eps)[0])/(2*eps)
        check('segment_gradient',abs(a-ga)<1e-7 and abs(b-gb)<1e-7)
    for bad in [[],[['A',1,1]],[['A',0,1],['B',1,1]],[['A',1,-1],['B',1,1]]]:
        try:
            fit(bad)
        except ValueError:
            COUNTS['invalid_input_rejected']=COUNTS.get('invalid_input_rejected',0)+1
        else:
            raise AssertionError('invalid input accepted')


def main():
    exact_checks()
    numerical_checks()
    report={'status':'pass','checks':COUNTS,'total_checks':sum(COUNTS.values()),
            'exact_categories':[k for k in COUNTS if k in ['finite_orientation_identity','nonconvexity',
                'set_valued_orientation_identity','source_secant_equivalence','minimum_origin',
                'weighted_log_likelihood','full_radius_envelope_admissibility','exact_exponential_counterexample']],
            'lean':'not compiled or elaborated','numerical_optimization':'illustration only'}
    (ROOT/'checks'/'verification-results.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))

if __name__=='__main__':main()
