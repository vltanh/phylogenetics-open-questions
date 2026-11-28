"""Exact 32-cut reference law and regression checks for infer_quartet.py."""
import itertools
from fractions import Fraction as F
from functools import reduce
from math import lcm, prod

import numpy as np
from mpmath import iv

from infer_quartet import PATTERNS, SPLITS, infer


def reference(order, star=False, separate=False):
    # Scaled lengths and integer shape give rational gamma survival probabilities.
    pi = [F(i,10) for i in [1,2,3,4]]
    eta = pi[::-1] if separate else pi
    p, alpha = F(1,5), 2
    lengths = [F(1,5),F(2,5),F(3,10),F(1,2),F(0) if star else F(1,2)]
    edges = [(0,4),(1,4),(2,5),(3,5),(4,5)]
    law = dict.fromkeys(PATTERNS,F(0))
    for cut in itertools.product((0,1), repeat=5):
        stay = [i for i in range(5) if not cut[i]]
        gone = [i for i in range(5) if cut[i]]
        baseline = sum((lengths[i] for i in stay), F(0))
        weight = sum((-1)**sum(mask)/(1+baseline+sum(lengths[j] for j,b in zip(gone,mask) if b))**alpha
                     for mask in itertools.product((0,1),repeat=len(gone)))
        assert weight >= 0
        group = list(range(6))
        for i in stay:
            a,b = edges[i]; u,v = group[a],group[b]
            group = [u if z==v else z for z in group]
        for glob in PATTERNS:
            loc = [glob[i] for i in order]
            labels = dict(zip(group[:4],loc))
            if all(labels[k] == c for k,c in zip(group,loc)):
                law[glob] += (1-p)*weight*prod(pi[c] for c in labels.values())
    for i in range(4):
        law[(i,)*4] += p*eta[i]
    assert sum(law.values())==1
    return law, pi, [float(x) for x in [p,alpha,*lengths]]


def exact_counts(law):
    total = reduce(lcm,(x.denominator for x in law.values()))
    return {u:int(total*p) for u,p in law.items()}


def main():
    iv.dps = 50
    for i,order in enumerate(SPLITS):
        unequal = i==1
        law,pi,truth = reference(order,separate=unequal)
        counts = {u: 10000*v for u,v in exact_counts(law).items()}  # Synthetic multiplicities for interval regression.
        result = infer(list('1234'),counts,.05,unequal)
        assert result['split_order']==[str(i+1) for i in order]
        assert np.max(np.abs(np.array(result['point_estimate'])-truth)) < 1e-8
        assert result['topology_certified']
        cert = result['parameter_certificate']
        assert cert and all(lo<=v<=hi for (lo,hi),v in zip(cert['parameter_intervals'],truth))
        expected_eta = pi[::-1] if unequal else pi
        if unequal:
            assert np.allclose(result['invariant_frequencies_estimate'],list(map(float,expected_eta)))
        assert max(abs(x) for j,x in enumerate(result['contrast_scores']) if i!=j)<1e-14
        print('exact law',i,'separate',unequal,'bound',cert['contraction_upper'])
    law,pi,_ = reference(SPLITS[0],star=True)
    star = infer(list('1234'),exact_counts(law),.05,False,pi,True)
    assert max(abs(x) for x in star['contrast_scores'])<1e-14 and not star['topology_certified']
    law,pi,_ = reference(SPLITS[2])
    rng = np.random.default_rng(54)
    counts = dict(zip(PATTERNS,map(int,rng.multinomial(1000000,[float(x) for x in law.values()]))))
    known = infer(list('1234'),counts,.05,False,pi,True)
    assert known['split_order']==['1','4','3','2'] and known['topology_certified']
    fit = infer(list('1234'),counts,.05,False,pi)
    assert fit['topology_certified'] and fit['parameter_certificate'] is None
    print('seeded fit p, alpha', fit['point_estimate'][:2])
    # Four all-equal columns provide neither topology evidence nor a valid certificate.
    sparse = {u:int(len(set(u))==1) for u in PATTERNS}
    assert not infer(list('1234'),sparse,.05,False,pi,True)['topology_certified']
    print('star, sparse alignment, and one-million-site multinomial topology checks passed')

    # A fixed six-leaf tree with cherries AB, CD, EF. At each site cut one
    # internal edge, then color the two components independently and uniformly.
    from infer_tree import infer_tree
    columns = []
    for pair in [(0,1),(2,3),(4,5)]:
        for u,v in itertools.product('ACGT',repeat=2):
            columns.append(''.join(u if i in pair else v for i in range(6)))
    records = [''.join(col[i] for col in columns)*500 for i in range(6)]
    six = infer_tree(list('ABCDEF'),records,0,.05,[F(1,4)]*4)
    assert six['certified_calls'] == 10
    assert six['unrooted_newick'] == "('A','B',(('C','D'),('E','F')));"
    print('six-taxon tree, 10/10 calls certified')

if __name__ == '__main__':
    main()
