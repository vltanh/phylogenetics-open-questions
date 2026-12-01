#!/usr/bin/env python3
"""Exact fitted posterior-edge test for a positive CFN three-leaf star.

Input order: +++, ---, ++-, --+, +-+, -+-, +--, -++.
All comparisons and the returned p-value are rational. A failed positive-fit
feasibility check is reported; it is not replaced by a different null model.
"""
from fractions import Fraction as F
from itertools import product
from math import comb, prod
import argparse
import json

REPS = ((1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1))

def fit_correlations(totals):
    n = sum(totals)
    if n <= 0 or any(t <= 0 for t in totals):
        raise ValueError('Every antipodal total must be positive.')
    q = [F(t,n) for t in totals]
    a = q[0]+q[1]-q[2]-q[3]
    b = q[0]-q[1]+q[2]-q[3]
    c = q[0]-q[1]-q[2]+q[3]
    if min(a,b,c) <= 0:
        raise ValueError('Empirical pair correlations are not all positive.')
    squares = (a*b/c, a*c/b, b*c/a)
    if not all(0 < x < 1 for x in squares):
        raise ValueError('The empirical even distribution has no positive interior CFN fit.')
    return a,b,c

def statistic_from_splits(totals, plus, correlations=None):
    n = sum(totals)
    a,b,c = correlations if correlations is not None else fit_correlations(totals)
    v = a*b/c
    d = [F(2*k-t,n) for t,k in zip(totals,plus)]
    means = [sum(dj*rep[i] for dj,rep in zip(d,REPS)) for i in range(3)]
    kbar = sum(dj*(v+a*s2+b*s3+a*b*s2*s3)/(1+a*s2+b*s3+c*s2*s3)
               for dj,(_,s2,s3) in zip(d,REPS))
    m2 = kbar*kbar/v
    terms = ((m2+means[0]**2-2*kbar*means[0])/(1-v),
             (m2+means[1]**2-2*a*kbar*means[1]/v)/(1-a*a/v),
             (m2+means[2]**2-2*b*kbar*means[2]/v)/(1-b*b/v))
    return n*sum(terms)

def exact_test(counts):
    if len(counts) != 8 or any(not isinstance(x,int) or x < 0 for x in counts):
        raise ValueError('Supply eight nonnegative integer counts.')
    totals = tuple(counts[2*j]+counts[2*j+1] for j in range(4))
    plus = tuple(counts[2*j] for j in range(4))
    correlations = fit_correlations(totals)
    observed = statistic_from_splits(totals,plus,correlations)
    binomial_rows = [[comb(t,k) for k in range(t+1)] for t in totals]
    tail = 0
    for split in product(*(range(t+1) for t in totals)):
        if statistic_from_splits(totals,split,correlations) >= observed:
            tail += prod(row[k] for row,k in zip(binomial_rows,split))
    n = sum(totals)
    return {'sample_size':n, 'pair_totals':totals,
            'pair_correlations':[str(x) for x in correlations],
            'statistic':str(observed), 'p_value':str(F(tail,2**n)),
            'enumerated_splits':prod(t+1 for t in totals),
            'null':'CFN global complement symmetry conditional on the antipodal totals',
            'fit':'positive interior three-leaf CFN maximum-likelihood fit'}

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('counts',nargs=8,type=int)
    args=parser.parse_args()
    print(json.dumps(exact_test(args.counts),indent=2))

if __name__=='__main__':main()
