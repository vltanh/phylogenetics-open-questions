#!/usr/bin/env python3
"""Independent exact enumeration. Not a Lean compiler or a proof of a continuum bound.

Enumerates actual vertex assignments on all 26 five-leaf phylogenetic trees and
all admissible likelihood corners at u=1/8. Multiaffinity ensures corner maxima
are global. The source proof establishes the continuum inequalities symbolically.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import argparse
import json

TAXA = frozenset(range(1, 6))
PAIRS = tuple(combinations(TAXA, 2))
BINARY = tuple((a, b, next(iter(TAXA - set(a) - set(b))))
               for a, b in combinations(PAIRS, 2) if set(a).isdisjoint(b))
TREES = [(tuple(TAXA), False, False)]
TREES += [(pair + tuple(TAXA - set(pair)), True, False) for pair in PAIRS]
TREES += [(a+b+(e,), True, True) for a, b, e in BINARY]
PATTERNS = ((1, 2), (1, 4), (2, 4), (3, 4))
WEIGHTS = (2, 2, 2, 1)


def extensions(tree, pattern):
    order, active_l, active_r = tree
    states = tuple(int(x in pattern) for x in order)
    for l, m, r in product((0, 1), repeat=3):
        if (not active_l and l != m) or (not active_r and m != r):
            continue
        vertices = (l, l, r, r, m, l, m)
        targets = states + (m, r)
        yield tuple(x != y for x, y in zip(vertices, targets))


def probability(tree, pattern, p):
    answer = Q(0)
    for changes in extensions(tree, pattern):
        term = Q(1, 2)
        for change, prob in zip(changes, p):
            term *= prob if change else 1-prob
        answer += term
    return answer


def check(u=Q(1, 8), n=2):
    assert len(TREES) == 26
    rows=[]
    for index, tree in enumerate(TREES):
        order, al, ar = tree
        scores = [min(sum(ext) for ext in extensions(tree, f)) for f in PATTERNS]
        bounds = ([Q(0), u],)*5 + (([Q(0),u] if al else [Q(0)]),
                                 ([Q(0),u] if ar else [Q(0)]))
        corners = tuple(product(*bounds))
        maxima = [max(probability(tree, f, p) for p in corners) for f in PATTERNS]
        score = n*sum(scores[:3])+scores[3]
        likelihood = (maxima[0]*maxima[1]*maxima[2])**n*maxima[3]
        rows.append(dict(index=index, order=order, left_active=al, right_active=ar,
                         parsimony=score, likelihood=str(likelihood),
                         site_maxima=[str(x) for x in maxima]))
    best_mp=min(r['parsimony'] for r in rows)
    best_ml=max(Q(r['likelihood']) for r in rows)
    mp=[r['index'] for r in rows if r['parsimony']==best_mp]
    ml=[r['index'] for r in rows if Q(r['likelihood'])==best_ml]
    if (u,n)==(Q(1,8),2):
        assert mp==[11] and ml==[12], (mp,ml)
        assert rows[11]['parsimony']==11 and rows[12]['parsimony']==12
        ratio=Q(rows[12]['likelihood'])/Q(rows[11]['likelihood'])
        assert ratio == Q(282475249,268435456)>1
    return dict(u=str(u), N=n, columns=3*n+1, topologies=26,
                unique_mp=mp, unique_ml=ml, rows=rows)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    report=check()
    if args.output:
        args.output.write_text(json.dumps(report,indent=2)+'\n')
    print('PASS: all 26 topologies; exact probability corners and parsimony extensions')
    print('Unique MP: index11, score11; unique ML: index12, score12')
    print('Likelihood ratio: 282475249/268435456 > 1; seven binary sites')

if __name__=='__main__':
    main()
