#!/usr/bin/env python3
"""Deterministic exact checks of the conditional, symbolic and posterior algorithms."""
import argparse
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
import time

from pruning import (Node, canonical, clean, exit_rate, full_table, generator,
                     likelihood, parse_tree, root_moment, states)
from prior import integrate, posterior, site_polynomial
from intervals import likelihood_interval

HERE = Path(__file__).resolve().parent


def load(name):
    return parse_tree(json.loads((HERE/'examples'/f'{name}.json').read_text())['tree'])


def run():
    five, six = load('five'), load('six')
    report = {}
    tables = []
    for name, tree in [('five', five), ('six', six)]:
        start = time.perf_counter()
        table = full_table(tree)
        assert len(table) == 4**len(tree.taxa)
        assert min(table.values()) > 0
        assert sum(table.values(), F(0)) == 1
        tables.append({'case':name, 'taxa':len(tree.taxa),'entries':len(table),
                       'distinct_JC_patterns':len({canonical(p) for p in product(range(4),repeat=len(tree.taxa))}),
                       'sum':'1','minimum':str(min(table.values()))})
        print(f'{name}: checked {len(table)} positive normalized probabilities in {time.perf_counter()-start:.3f}s', flush=True)
    report['conditional_tables'] = tables
    # The two polynomial evaluations use distinct bases: Newton divided
    # differences versus cached Lagrange spectral projectors.
    count = 0
    for p in sorted({canonical(x) for x in product(range(4), repeat=5)}):
        polynomial = site_polynomial(five, p)
        symbolic = sum((coefficient*F(1,2**int(sum(w))) for w,coefficient in polynomial.items()), F(0))
        assert all(sum(w).denominator == 1 for w in polynomial)
        assert symbolic == likelihood(five,p)
        count += 1
    report['conditional_vs_symbolic_exact_patterns'] = count
    report['annihilator_capacities'] = []
    for n in range(1,11):
        c,r=F(2),F(3)
        v={s:F((-1)**i*(i%7+1),11) for i,s in enumerate(states(n))}
        for k in range(n+1):
            out=generator(v,c,r)
            for s,x in v.items():
                out[s]=out.get(s,F(0))+exit_rate(k,c,r)*x
            v=clean(out)
        assert not v
        assert all(0<=root_moment(s,c,r)<=1 for s in states(n))
        report['annihilator_capacities'].append(n)
    # Marginalization of each of six leaves, without constructing a gene tree.
    pattern=(0,1,2,3,0,1)
    for i in range(6):
        missing=list(pattern);missing[i]=None
        total=F(0)
        for x in range(4):
            p=list(pattern);p[i]=x
            total+=likelihood(six,tuple(p))
        assert total==likelihood(six,tuple(missing))
    report['exact_single_leaf_marginalizations']=6
    # General rational times: certified outward arithmetic, no trusted exp.
    lo,hi,work=likelihood_interval(five,(0,0,1,2,3),digits=30)
    assert hi-lo <= F(1,10**30) and 0<lo<hi<1
    report['general_time_interval']={'lower':str(lo),'upper':str(hi),'width':str(hi-lo),**work}
    # An independently evaluable two-taxon analytic formula.
    import mpmath as mp
    mp.mp.dps=100
    pair=Node('',F(7,10),F(3,2),F(2,3),
              (Node('a',F(0),F(1),F(2,3)),Node('b',F(0),F(1),F(2,3))))
    a,b,_=likelihood_interval(pair,(0,1),digits=50)
    q=mp.exp(-mp.mpf(14)/15)*mp.mpf(9)/17
    expected=(1-q)/16
    def mpf(x):return mp.mpf(x.numerator)/x.denominator
    assert mpf(a)<expected<mpf(b)
    report['pair_interval_matches_100_digit_formula']=True
    # Full five-taxon topology posterior, not a quartet-assembly score.
    start=time.perf_counter()
    probs=posterior(tuple('abcde'),{(0,0,1,2,3):1},F(1),F(1),F(1),'lily')
    assert len(probs)==105 and min(probs.values())>0 and sum(probs.values(),F(0))==1
    # For one site the correctly ordered Lily and shared-age calculations agree.
    shared=posterior(tuple('abcde'),{(0,0,1,2,3):1},F(1),F(1),F(1),'shared')
    assert probs==shared
    report['five_taxon_full_posterior']={'topologies':105,'all_positive':True,'sum':'1',
       'one_site_lily_shared_equal':True,'maximizers':[k for k,v in probs.items() if v==max(probs.values())]}
    print(f'105-topology posterior verified in {time.perf_counter()-start:.3f}s',flush=True)
    report['lean_compiled_by_this_numerical_check']=False
    report['status']='passed'
    return report


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    result=run()
    text=json.dumps(result,indent=2)+'\n'
    if args.write:(HERE/'results.json').write_text(text)
    print(text,end='')
