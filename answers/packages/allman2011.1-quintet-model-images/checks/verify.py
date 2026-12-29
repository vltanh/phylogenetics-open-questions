#!/usr/bin/env python3
"""Exact checks of gene-tree laws and invariants."""
from fractions import Fraction as F
from itertools import product,permutations
from collections import Counter
import json
import sympy as sp
from model import *
from kingman import gene_law

def check_general():
    from kingman import distribution, edges, invariant_basis
    from math import prod

    tree = (((((0, 1), 2), 3), 4), 5)
    views = [(0, 1, 2, 3, 4), (0, 2, 3, 4, 5), (0, 1, 3, 4, 5)]

    def observed(factors):
        edge = dict(zip(edges(tree), factors))
        x, y, z, t = factors
        laws = []
        for labels, params in zip(views, [(x, y, z), (y, z, t), (x*y, z, t)]):
            raw = distribution(tree, edge, sum(1 << i for i in labels))
            u = tuple(raw[tuple(sorted(relabel_mask(m, labels) for m in pair))]
                      for pair in TOPOLOGIES)
            assert u == forward('caterpillar', *params)
            laws.append(u)
        return laws

    def residual(laws):
        u, v, w = (decode('caterpillar', law)['x'] for law in laws)
        return w - u*v

    left = F(1, 2), F(1, 3), F(1, 5), F(1, 7)
    right = F(2, 3), F(3, 4), F(4, 5), F(5, 6)
    a, b = observed(left), observed(right)
    mixture = [tuple((x+y)/2 for x, y in zip(i, j)) for i, j in zip(a, b)]
    assert residual(a) == residual(b) == 0
    assert residual(mixture) == (left[0]-right[0])*(left[1]-right[1])/4 != 0

    keys, columns, basis = invariant_basis(SHAPES['balanced'], 2)
    assert len(columns) - len(basis) == 14
    point = dict(zip(TOPOLOGIES, forward('balanced', F(2,3), F(2,5), F(3,7))))
    row = sp.Matrix([[prod(point[keys[j]] for j in c) for c in columns]])
    assert all((row*v).is_zero_matrix for v in basis)
    for witness in [dict(x=F(1,2),r=F(1,2),m=F(1,5),n=F(1,20)),
                    dict(x=F(1,2),r=F(1,2),m=F(1,4),n=F(1,100))]:
        point = dict(zip(TOPOLOGIES, encode('balanced', witness)))
        row = sp.Matrix([[prod(point[keys[j]] for j in c) for c in columns]])
        assert all((row*v).is_zero_matrix for v in basis) == (witness['m'] == F(1,4))
    tiny = forward('pseudo', F(1, 10**500), F(1,2), F(1,3))
    assert classify('pseudo', tiny)['status'] == 'in_model'
    return dict(six_taxon_mixture=str(residual(mixture)),
                balanced_quadratic_dimension=len(basis))


def check():
    counts=Counter()
    for shape,fields in [('balanced','x r m n'),('caterpillar','x y m n p'),('pseudo','x y m p')]:
        symbols=sp.symbols(fields);d=dict(zip(fields.split(),symbols));u=encode(shape,d)
        assert all(sp.expand(decode(shape,u)[key]-value)==0 for key,value in d.items())
        assert sp.expand(sum(u)-1)==0
        counts['symbolic_codec_and_normalization']+=2
    grid=list(product([F(0),F(1,3),F(1,2),F(1)],repeat=3))
    for shape in SHAPES:
        laws=[]
        for x,y,z in grid:
            u=forward(shape,x,y,z);laws.append(u)
            assert sum(u)==1 and min(u)>=0
            for domain,expected in [('closed',True),('finite',min(x,y,z)>0),
                                    ('positive',min(x,y,z)>0 and max(x,y,z)<1)]:
                result=classify(shape,u,domain,bits=48)
                assert (result['status']=='in_model')==expected,(shape,(x,y,z),domain,result)
                counts['exact_domain_classifications']+=1
                if expected and 'survival_intervals' in result:
                    for key,value in zip(('x','y','z'),(x,y,z)):
                        lo,hi=map(F,result['survival_intervals'][key]);assert lo<=value<=hi
                        counts['certified_inverse_intervals']+=1
        for i,(x,y,z) in enumerate(grid):
          for j,(a,b,c) in enumerate(grid):
            predicted=(x==a and y*z==b*c and (x*y*z==0 or (y==b and z==c))) if shape=='balanced' else (
                x==a and y==b and (x*y==0 or z==c))
            assert (laws[i]==laws[j])==predicted
            counts['exact_fibre_pairs']+=1
        for xyz in product([F(1,3),F(1,2),F(3,4)],repeat=3):
            actual=gene_law(shape,*xyz)
            assert actual==forward(shape,*xyz),(shape,xyz,actual,forward(shape,*xyz))
            counts['independent_full_kingman_laws']+=1
            counts['independent_topology_probabilities']+=15
    witness1=encode('balanced',dict(x=F(1,2),r=F(1,2),m=F(1,5),n=F(1,20)))
    witness2=encode('balanced',dict(x=F(1,2),r=F(1,2),m=F(1,4),n=F(1,100)))
    for u in (witness1,witness2):
        assert sum(u)==1 and min(u)>0
        assert u[0]>u[1]>u[4]>u[6] and u[0]>u[3]>u[4]
        assert encode('balanced',decode('balanced',u))==u
        assert classify('balanced',u)['status']=='outside_exact_model'
        assert candidate_models(u)==[]
        counts['strict_nonmodel_witnesses']+=1
    assert witness2==forward('balanced',F(1,2),F(1,5),F(5,2))
    seen=set()
    for shape,tree in SHAPES.items():
      base=forward(shape,F(1,3),F(1,2),F(2,3))
      for perm in permutations(range(5)):
        key=canonical(relabel_tree(tree,perm))
        if key in seen:continue
        seen.add(key)
        observed=[F(0)]*15
        for pair,p in zip(TOPOLOGIES,base):
            observed[INDEX[tuple(sorted(relabel_mask(m,perm) for m in pair))]]=p
        fits=candidate_models(observed,'positive',bits=32)
        assert len(fits)==1 and fits[0]['rooted_tree']==repr(key)
        counts['all_labelled_positive_models']+=1
    return dict(status='passed',checks=dict(counts),
        witness_laws={'linear':[str(v) for v in witness1],'algebraic':[str(v) for v in witness2]},
        general=check_general())

if __name__=='__main__':print(json.dumps(check(),indent=2))
