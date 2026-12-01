#!/usr/bin/env python3
"""Exact independent checks of all five-taxon scores and positive certificates.

Only the standard library is used. No simulation, Lean execution or numerical
polynomial sampling substitutes for the 86 exact polynomial identity checks.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import json
import re
import verify as v

ROOT = Path(__file__).resolve().parents[1]


class Poly:
    """Sparse Q[X,Y,W] with exact arithmetic, independent of the generator."""
    def __init__(self, value=0):
        self.terms = ({k: F(c) for k,c in value.items() if c} if isinstance(value,dict)
                      else {(0,0,0):F(value)} if value else {})
    @staticmethod
    def cast(value): return value if isinstance(value,Poly) else Poly(value)
    def __add__(self, other):
        out=defaultdict(F,self.terms)
        for k,c in self.cast(other).terms.items():out[k]+=c
        return Poly(out)
    __radd__=__add__
    def __neg__(self):return Poly({k:-c for k,c in self.terms.items()})
    def __sub__(self, other):return self+-self.cast(other)
    def __rsub__(self, other):return self.cast(other)+-self
    def __mul__(self, other):
        out=defaultdict(F)
        for a,c in self.terms.items():
            for b,d in self.cast(other).terms.items():
                out[tuple(x+y for x,y in zip(a,b))]+=c*d
        return Poly(out)
    __rmul__=__mul__
    def __truediv__(self, other):return Poly({k:c/F(other) for k,c in self.terms.items()})
    def __pow__(self, n):
        assert isinstance(n,int) and n>=0
        out=Poly(1)
        for _ in range(n):out=out*self
        return out
    def __eq__(self, other):return self.terms==self.cast(other).terms


def p_law(x,y,z):
    a=1-2*x/3-2*y/3+4*x*y/9-2*x*y*z**6/45
    b=y*(x*z**6-25*x+30)/90
    c=x*(y*z**6-25*y+30)/90
    d=x*y*(z**6+5)/90
    e=x*y*(5-2*z**6)/45
    return [a,b,b,c,d,d,d,e,d,d,e,d,c,d,d]


def compress_six(p):
    assert all(c%6==0 for _,_,c in p.terms)
    return Poly({(a,b,c//6):v for (a,b,c),v in p.terms.items()})


def canonical(t):
    if isinstance(t,int):return t
    a,b=map(canonical,t)
    return (a,b) if min(v.taxa(a))<min(v.taxa(b)) else (b,a)


@lru_cache(None)
def ordered_trees(xs):
    if len(xs)==1:return (xs[0],)
    answer=[]
    for k in range(1,len(xs)):
        for left in combinations(xs,k):
            right=tuple(x for x in xs if x not in left)
            answer.extend((a,b) for a in ordered_trees(left) for b in ordered_trees(right))
    return tuple(answer)


def newick(t):return str(t) if isinstance(t,int) else '('+newick(t[0])+','+newick(t[1])+')'


def data():
    candidates=sorted({canonical(t) for t in v.trees(tuple(range(5)))},key=repr)
    genes=sorted({min(v.roots(t),key=repr) for t in v.trees(tuple(range(5)))},key=repr)
    pairs=[tuple(sorted(tuple(c) for c in combinations(range(5),2)
        if frozenset(c) in v.edges(g) or v.taxa(g)-frozenset(c) in v.edges(g))) for g in genes]
    pseudos=[]
    for a,b in pairs:
        c=next(iter(set(range(5))-set(a)-set(b)))
        pseudos.append(canonical(((a,b),c)))
    root_to_gene={canonical(t):i for i,g in enumerate(genes) for t in v.roots(g)}
    underlying=[root_to_gene[t] for t in candidates]
    costs=[[v.umdc(g,t) for g in genes] for t in candidates]
    pseudo_costs=[[v.umdc(g,t) for g in genes] for t in pseudos]
    return candidates,genes,pairs,pseudos,underlying,costs,pseudo_costs


def source_trees(name, index):
    source=(ROOT/'lean/UMDCBias/Defs.lean').read_text()
    block=re.search(r'def '+re.escape(name)+r'\b.*? :=\s*!\[(.*?)\]\['+index+r'\]',source,re.S).group(1)
    tokens=re.findall(r'\.leaf|\.node|[0-9]+|[()]',block);at=0
    def tree():
        nonlocal at
        assert tokens[at]=='(';at+=1;kind=tokens[at];at+=1
        if kind=='.leaf':out=int(tokens[at]);at+=1
        else:assert kind=='.node';out=(tree(),tree())
        assert tokens[at]==')';at+=1;return out
    result=[]
    while at<len(tokens):result.append(tree())
    return result


def verify():
    candidates,genes,pairs,pseudos,under,costs,pcost=data()
    assert source_trees('fiveSpecies','k')==candidates
    assert source_trees('fivePseudo','j')==pseudos
    assert source_trees('fiveGene','j')==genes
    source=(ROOT/'lean/UMDCBias/Defs.lean').read_text()
    underlying_text=re.search(r'def fiveUnderlying.*?!\[(.*?)\]\[k\]',source,re.S).group(1)
    assert [int(x) for x in underlying_text.split(',')]==under
    matrix_text=re.search(r'def fiveSharedValues.*?!\[(.*?)\]\[i\]\[j\]',source,re.S).group(1)
    assert list(map(int,re.findall(r'[0-9]+',matrix_text)))==[
        len(set(pairs[i])&set(pairs[j])) for i in range(15)for j in range(15)]
    ordered=ordered_trees(tuple(range(5)))
    assert len(ordered)==1680
    assert set(map(canonical,ordered))==set(candidates) and len(candidates)==105
    assert len(set(pairs))==len(set(pseudos))==15
    assert {frozenset(p) for p in pairs}=={
        frozenset((a,b)) for a,b in combinations(combinations(range(5),2),2) if not set(a)&set(b)}
    for i,s in enumerate(candidates):
        assert pseudos[under[i]] in {canonical(t) for t in v.graph_roots(s)}
        for j,g in enumerate(genes):
            assert costs[i][j]==min(v.lca_dc(t,s) for t in v.graph_roots(g))
            assert pcost[under[i]][j]<=costs[i][j]
        if s!=pseudos[under[i]]:assert any(a>b for a,b in zip(costs[i],pcost[under[i]]))
    for i in range(15):
        for j in range(15):assert pcost[i][j]==2-len(set(pairs[i])&set(pairs[j]))
    print('PASS: all 1,680 ordered trees reduce to 105; all 1,575 actual costs/LCA checks; 225 split identities; Lean literal inputs aligned.')

    X,Y,W=[Poly({tuple(int(i==j) for i in range(3)):1}) for j in range(3)]
    laws={'C':[compress_six(p) for p in v.c_law(X,Y,W)],
          'B':v.b_law(X,Y,W), 'P':[compress_six(p) for p in p_law(X,Y,W)]}
    for law in laws.values():assert sum(law,Poly())==1
    certs=json.loads((ROOT/'checks/five_positive_certificates.json').read_text())
    for cert in certs:
        expected=laws[cert['kind']][cert['index']] if cert['type']=='law' else sum(
            (p*(a-b) for p,a,b in zip(laws[cert['kind']],pcost[cert['index']],pcost[cert['reference']])),Poly())
        actual=Poly()
        assert cert['terms']
        for beta,q in cert['terms']:
            coefficient=F(q);assert coefficient>0
            term=Poly(coefficient)
            for variable,d,b in zip((X,Y,W),cert['degree'],beta):
                assert 0<=b<=d
                term=term*variable**b*(1-variable)**(d-b)
            actual+=term
        assert actual==expected,cert
    boundary=18*(1-Y)-3*X*Y+X*Y**3*(2+W)
    assert sum((p*(a-b)for p,a,b in zip(laws['C'],pcost[2],pcost[0])),Poly())==boundary/18
    print('PASS: 86 exact positive polynomial certificates, all 3 normalizations, and known split boundary.')

    points=list(product([F(1,10),F(1,2),F(9,10),F(99,100)],repeat=3))
    y,z=F(99,100),F(1,2);x=18*(1-y)/(3*y-y**3*(2+z**6))
    assert 0<x<1
    points.append((x,y,z))
    fullchecks=0;plawchecks=0;regions={};examples={}
    for kind,lawfunc in [('C',v.c_law),('B',v.b_law),('P',p_law)]:
        for x,y,z in points:
            weights=lawfunc(x,y,z)
            assert all(p>0 for p in weights) and sum(weights)==1
            if kind=='P':
                law=v.msc_law(pseudos[0],{frozenset([0,1]):x,frozenset([3,4]):y,frozenset([0,1,3,4]):z})
                assert weights==[law[g] for g in genes];plawchecks+=1
            scores=[sum(w*c for w,c in zip(weights,row))for row in costs]
            best={candidates[k] for k,s in enumerate(scores)if s==min(scores)}
            f=18*(1-y)-3*x*y+x*y**3*(2+z**6)
            expected=({pseudos[0]} if f>0 else {pseudos[2]} if f<0 else {pseudos[0],pseudos[2]}) if kind=='C' else {pseudos[0]}
            assert best==expected,(kind,x,y,z)
            fullchecks+=1
            region=(('positive'if f>0 else'negative'if f<0 else'zero')if kind=='C'else'unique')
            regions[kind+':'+region]=regions.get(kind+':'+region,0)+1
            if kind=='C' and region not in examples:
                examples[region]={'X':str(x),'Y':str(y),'Z':str(z),'F':str(f),'minimizers':[newick(t)+';'for t in sorted(best,key=repr)]}
    print(f'PASS: {fullchecks} full 105-candidate MSC comparisons, including exact boundary; {plawchecks} independent P laws.')
    output={'ordered_tree_count':1680,'rooted_topology_count':105,'actual_score_cells':1575,
            'split_identity_cells':225,'positive_polynomial_certificates':len(certs),
            'full_law_checks':fullchecks,'independent_pseudocaterpillar_laws':plawchecks,
            'regions':regions,'caterpillar_examples':examples,
            'simulation':False,'lean_literal_inputs_aligned':True,'lean_compiled':False}
    (ROOT/'checks/five_classification_results.json').write_text(json.dumps(output,indent=2)+'\n')
    table={'gene_order':[newick(g)+';'for g in genes],
           'cherries':pairs,'pseudocaterpillars':[newick(t)+';'for t in pseudos],
           'candidates':[newick(t)+';'for t in candidates],
           'underlying':under,'costs':costs,'pseudo_costs':pcost}
    (ROOT/'checks/five_combinatorial_certificate.json').write_text(json.dumps(table,indent=2)+'\n')
    return output


if __name__=='__main__':verify()
