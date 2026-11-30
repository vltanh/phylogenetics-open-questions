#!/usr/bin/env python3
"""Exact independent UMDC, MSC, contraction and all-shape checks.

No simulation, optimization, external packages or Lean execution. An independent
LCA-path reconciliation computes the score, graph-edge rooting checks the recursive
root list, and labeled Kingman histories compute the MSC laws without using their
closed-form polynomial formulas.
"""
from pathlib import Path
import sys,json
from collections import defaultdict
from fractions import Fraction as F
from math import comb
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'tools'))
import witness
from functools import lru_cache
from itertools import combinations,product

def fork(a,b): return tuple(sorted((a,b),key=repr))
@lru_cache(None)
def taxa(t): return frozenset([t]) if isinstance(t,int) else taxa(t[0])|taxa(t[1])
@lru_cache(None)
def trees(xs):
 if len(xs)==1:return (xs[0],)
 first=xs[0]; rest=xs[1:]; out=[]
 for k in range(len(rest)):
  for sub in combinations(rest,k):
   a=(first,)+sub;b=tuple(x for x in rest if x not in sub)
   out.extend(fork(l,r) for l in trees(a) for r in trees(b))
 return tuple(out)
@lru_cache(None)
def edges(t):
 if isinstance(t,int): return frozenset()
 a,b=t
 return edges(a)|edges(b)|{taxa(a),taxa(b)}
@lru_cache(None)
def lineage(t,c):
 if taxa(t)<=c:return 1
 if isinstance(t,int):return 0
 return lineage(t[0],c)+lineage(t[1],c)
@lru_cache(None)
def dc(t,s):return sum(lineage(t,c)-1 for c in edges(s))
@lru_cache(None)
def placements(t,o):
 ans=[fork(t,o)]
 if not isinstance(t,int):
  a,b=t;ans+=placements(a,fork(b,o));ans+=placements(b,fork(a,o))
 return ans
@lru_cache(None)
def roots(t):
 if isinstance(t,int):return (t,)
 a,b=t
 return tuple(set(placements(a,b)+placements(b,a)))
@lru_cache(None)
def umdc(g,s):return min(dc(t,s) for t in roots(g))
def graft(t,parts):return parts[t] if isinstance(t,int) else fork(graft(t[0],parts),graft(t[1],parts))

def merge_forest(forest, i, j):
    a, b = forest[i], forest[j]
    merged = tuple(sorted((a, b), key=repr))
    return tuple(sorted([v for k, v in enumerate(forest) if k not in (i, j)] + [merged], key=repr))


def history_weight(n, j, e):
    """Time integral for ONE specified merger sequence ending with j lineages.

    The k-lineage total departure rate is C(k,2), and each specified pair
    merges at rate one. Partial fractions give the distinct-rate formula.
    """
    out = F(0)
    for h in range(j, n + 1):
        denominator = 1
        for k in range(j, n + 1):
            if k != h:
                denominator *= comb(k, 2) - comb(h, 2)
        out += e ** comb(h, 2) / denominator
    return out


def finite_population(forest, e):
    n = len(forest)
    by_count = {forest: F(1)}
    answer = defaultdict(F)
    for j in range(n, 0, -1):
        w = history_weight(n, j, e)
        for state, multiplicity in by_count.items():
            answer[state] += multiplicity * w
        nxt = defaultdict(F)
        for state, multiplicity in by_count.items():
            for i, k in combinations(range(j), 2):
                nxt[merge_forest(state, i, k)] += multiplicity
        by_count = nxt
    assert sum(answer.values()) == 1
    assert all(p >= 0 for p in answer.values())
    return answer


def infinite_population(forest):
    states = {forest: F(1)}
    for j in range(len(forest), 1, -1):
        nxt = defaultdict(F)
        for state, p in states.items():
            for i, k in combinations(range(j), 2):
                nxt[merge_forest(state, i, k)] += p / comb(j, 2)
        states = nxt
    return {state[0]: p for state, p in states.items()}




def graph_roots(t):
    adj={};leaf_label={};nextid=0
    def build(x):
        nonlocal nextid
        v=nextid;nextid+=1;adj[v]=set()
        if isinstance(x,int):leaf_label[v]=x
        else:
            for y in x:
                w=build(y);adj[v].add(w);adj[w].add(v)
        return v
    root=build(t);a,b=tuple(adj[root]);adj[a].remove(root);adj[b].remove(root)
    del adj[root];adj[a].add(b);adj[b].add(a)
    def orient(v,parent):
        if v in leaf_label:return leaf_label[v]
        children=[orient(w,v) for w in adj[v] if w!=parent]
        assert len(children)==2
        return fork(*children)
    return {fork(orient(v,w),orient(w,v)) for v in adj for w in adj[v] if v<w}


def lca_dc(g,s):
    depths={};whole=taxa(s)
    def species(x,d):
        depths[taxa(x)]=d
        if not isinstance(x,int):species(x[0],d+1);species(x[1],d+1)
    species(s,0)
    def mapped(x):return min((c for c in depths if taxa(x)<=c),key=len)
    total=0
    def gene(x):
        nonlocal total
        if isinstance(x,int):return
        parent=mapped(x)
        for y in x:
            total+=depths[mapped(y)]-depths[parent];gene(y)
    gene(g)
    return total-(2*len(whole)-2)


def c_law(x,y,z):
    a=1-2*x/3-2*y/3+x*y/3+x*y**3/18+x*y**3*z**6/90
    b=y/3-x*y/6-x*y**3/9+x*y**3*z**6/90
    c=y/3-x*y/6-x*y**3/18-2*x*y**3*z**6/45
    d=x/3-x*y/3+x*y**3/18+x*y**3*z**6/90
    e=x*y/6-x*y**3/9+x*y**3*z**6/90
    f=x*y/6-x*y**3/18-2*x*y**3*z**6/45
    h=x*y**3/18+x*y**3*z**6/90
    return [a,b,c,d,e,f,h,h,f,h,h,e,d,h,h]


def b_law(x,y,z):
    r=x*y**3*z/15;q=x*y*z*(5-3*y*y)/30;p=q+y*z*(1-x)/3
    c=x/3-x*y*z/3+r;a=1-2*x/3-2*y*z/3+x*y*z/3+r
    return [a,p,p,c,q,q,r,r,q,r,r,q,c,r,r]


def msc_law(s,edge_exp):
    def population(x,isroot=False):
        if isinstance(x,int):return {(x,):F(1)}
        left=population(x[0]);right=population(x[1]);out=defaultdict(F)
        for l,pl in left.items():
            for r,pr in right.items():out[tuple(sorted(l+r,key=repr))]+=pl*pr
        if isroot:return out
        result=defaultdict(F)
        for state,p in out.items():
            for nxt,q in finite_population(state,edge_exp[taxa(x)]).items():result[nxt]+=p*q
        return result
    root_states=population(s,True);law=defaultdict(F)
    for state,p in root_states.items():
        for g,q in infinite_population(state).items():law[min(roots(g),key=repr)]+=p*q
    assert sum(law.values())==1 and all(p>=0 for p in law.values())
    return law


@lru_cache(None)
def shapes(n):
    if n==1:return (0,)
    result=set()
    for k in range(1,n//2+1):
        for a in shapes(k):
            for b in shapes(n-k):result.add(fork(a,b))
    return tuple(sorted(result,key=repr))


def label_shape(t):
    i=0
    def go(x):
        nonlocal i
        if isinstance(x,int):j=i;i+=1;return j
        return fork(go(x[0]),go(x[1]))
    return go(t)


def verify():
    c=core_c=fork(fork(fork(fork(0,1),2),3),4)
    p=fork(fork(fork(0,1),fork(3,4)),2)
    b=fork(fork(fork(0,1),2),fork(3,4))
    genes=sorted({min(roots(t),key=repr) for t in trees(tuple(range(5)))},key=repr)
    costs=[[umdc(g,s) for g in genes] for s in [c,p,b]]
    assert costs==[[0,1,1,1,2,2,3,3,2,3,3,2,1,3,3],
      [0,1,1,1,2,2,2,2,2,2,2,2,1,2,2],
      [0,2,2,1,3,3,4,4,3,4,4,3,1,4,4]]
    for g in genes:
        assert set(roots(g))==graph_roots(g)
        for s in [c,p,b]:
            assert min(lca_dc(r,s) for r in graph_roots(g))==umdc(g,s)
            for r in roots(g):assert lca_dc(r,s)==dc(r,s)
    print('PASS: all 45 quintet UMDC costs; graph rootings and independent LCA reconciliation.')
    lawchecks=0
    for x,y,z in product([F(1,4),F(1,2),F(3,4)],repeat=3):
        for s,closed,gap in [(c,c_law,x*y**3*(5+z**6)/15),
                             (b,b_law,y*z*(F(2,3)+x/3+x*y*y/5))]:
            if s==c:edge={frozenset([0,1]):x,frozenset([0,1,2]):y,frozenset([0,1,2,3]):z}
            else:edge={frozenset([0,1]):x,frozenset([0,1,2]):y,frozenset([3,4]):z}
            law=msc_law(s,edge)
            assert [law[g] for g in genes]==closed(x,y,z)
            assert sum(law[g]*(umdc(g,s)-umdc(g,p)) for g in genes)==gap>0
            lawchecks+=1
    print('PASS:',lawchecks,'exact MSC laws and actual-score expected-gap formulas.')
    graftchecks=0
    for s in trees(tuple(range(5))):
        for g in genes:
            parts={i:i for i in range(5)};parts[0]=fork(0,5)
            assert umdc(graft(g,parts),graft(s,parts))==umdc(g,s);graftchecks+=1
    for s in [c,p,b]:
        for g in genes:
            for ga,sa in product(trees((0,5,6,7)),repeat=2):
                gp={i:i for i in range(5)};sp=dict(gp);gp[0]=ga;sp[0]=sa
                assert umdc(graft(g,gp),graft(s,sp))==umdc(g,s)+dc(ga,sa);graftchecks+=1
    print('PASS:',graftchecks,'graft contractions, including discordant four-taxon blocks.')
    certificates=[];shapechecks=0
    for n in range(6,17):
        for sh in shapes(n):
            s=label_shape(sh);kind,blocks=witness.extract(s)
            wrong=witness.core_p(*blocks)
            assert witness.unrooted_splits(s)==witness.unrooted_splits(wrong)
            assert s!=wrong and sorted(a for block in blocks for a in witness.labels(block))==list(range(n))
            if n<=8:
                certificates.append({'taxa':n,'true':witness.newick(s),'core':kind,
                    'block_sizes':[witness.tips(x) for x in blocks],'wrong_root':witness.newick(wrong)})
            shapechecks+=1
    assert shapechecks==19759 and len(certificates)==40
    assert witness.height(p)==3
    print('PASS:',shapechecks,'unlabeled shapes on 6–16 taxa; all 40 shapes on 6–8 taxa certified.')
    genes6=sorted({min(roots(t),key=repr) for t in trees(tuple(range(6)))},key=repr)
    six=[];budgetchecks=0
    for sh in shapes(6):
        s=label_shape(sh);kind,blocks=witness.extract(s);wrong=witness.core_p(*blocks)
        B=(2 if kind=='caterpillar' else 1)*4
        for g in genes6:
            assert abs(umdc(g,s)-umdc(g,wrong))<=B;budgetchecks+=1
        long={taxa(x) for x in blocks if not isinstance(x,int)}
        edge={cluster:(F(1,65536) if cluster in long else F(1,2)) for cluster in edges(s) if len(cluster)>1}
        law=msc_law(s,edge)
        actual=sum(pg*(umdc(g,s)-umdc(g,wrong)) for g,pg in law.items())
        delta=F(107,5120) if kind=='caterpillar' else F(103,480)
        lower=delta-3*len(long)*F(1,65536)*(delta+B)
        assert actual>=lower>delta/2
        six.append({'true':witness.newick(s),'core':kind,'expected_advantage':str(actual),'certified_lower_bound':str(lower)})
    print('PASS:',budgetchecks,'six-taxon perturbation bounds and 6 complete MSC counterexamples.')
    report={'simulation':False,'quintet_costs':costs,'msc_laws_checked':lawchecks,
        'graft_checks':graftchecks,'shape_checks':shapechecks,'six_taxon_bad_budget_checks':budgetchecks,
        'all_six_to_eight_shapes':certificates,'six_taxon_exact_msc_examples':six}
    (Path(__file__).parent/'results.json').write_text(json.dumps(report,indent=2)+'\n')
    print('WROTE: checks/results.json')


if __name__=='__main__':verify()
