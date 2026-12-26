#!/usr/bin/env python3
"""Exact PaPaRa-2011 monotypic profile tie solver (standard library only)."""
from fractions import Fraction
import argparse, json


def dp(query, m, mismatch=3, insertion=3, opening=2, extension=1):
    """Literal two-matrix source recurrence, carrying every retained-count pair."""
    n = len(query)
    D, E = {}, {}
    def best(options):
        v = min(x[0] for x in options)
        return v, set().union(*(x[1] for x in options if x[0] == v))
    for i in range(m + 1):
        D[i, 0] = (0, {(0, 0)})
    for j in range(1, n + 1):
        D[0, j] = (insertion*j, {(0, 0)})
    for i in range(1, m + 1):
        for j in range(1, n + 1):
            opts = [(D[i-1,j][0] + opening, D[i-1,j][1])]
            if (i-1,j) in E:
                opts.append((E[i-1,j][0] + extension, E[i-1,j][1]))
            E[i,j] = best(opts)
            da, db = (1,0) if query[j-1] == 'A' else (0,1)
            diagonal = (D[i-1,j-1][0] + (0 if da else mismatch),
                        {(a+da,b+db) for a,b in D[i-1,j-1][1]})
            discard = (D[i,j-1][0] + insertion, D[i,j-1][1])
            D[i,j] = best([diagonal, E[i,j], discard])
    return best([D[i,n] for i in range(m+1)])


def theorem(query, m, mismatch=3, insertion=3):
    a, b = query.count('A'), query.count('C')
    if a+b != len(query) or mismatch <= 0 or insertion <= 0 or m < 0:
        raise ValueError('Require AC query, nonnegative width, positive costs')
    k = min(a,m)
    limit = min(b,m-k)
    js = range(limit+1) if mismatch == insertion else ([limit] if mismatch < insertion else [0])
    counts = {(k,j) for j in js}
    values = {mismatch*j + insertion*(a-k+b-j) for _,j in counts}
    assert len(values) == 1
    return values.pop(), counts


def likelihood(query, m, p_a, p_c, null_a=None, null_c=None):
    """Exact best retained-count pairs among all default-primary-optimal traces."""
    score, counts = theorem(query, m)
    a,b = query.count('A'), query.count('C')
    scores = {}
    for k,j in counts:
        value = p_a**k * p_c**j
        if null_a is not None and null_c is not None:
            value *= null_a**(a-k) * null_c**(b-j)
        scores[k,j] = value
    optimum = max(scores.values())
    return score, optimum, sorted(kj for kj,v in scores.items() if v == optimum)


def witness(query, kept_a, kept_c):
    """Construct explicit no-internal-gap trace, preserving input order."""
    trace=[]
    for x in query:
        if x=='A' and kept_a:
            trace.append('M:A'); kept_a-=1
        elif x=='C' and kept_c:
            trace.append('M:C'); kept_c-=1
        else:
            trace.append('I:'+x)
    assert not kept_a and not kept_c
    return trace


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('query'); p.add_argument('width',type=int)
    p.add_argument('--mismatch',type=Fraction,default=Fraction(3))
    p.add_argument('--insertion',type=Fraction,default=Fraction(3))
    args=p.parse_args()
    score,counts=theorem(args.query,args.width,args.mismatch,args.insertion)
    out={'cost':str(score),'optimal_counts':sorted(counts),
         'traces':[witness(args.query,*kj) for kj in sorted(counts)]}
    print(json.dumps(out,indent=2))
