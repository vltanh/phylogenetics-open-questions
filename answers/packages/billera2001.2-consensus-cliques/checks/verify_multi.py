"""Independent exact tests for complete-multipartite observed split conflicts."""
from itertools import combinations, product
from fractions import Fraction as Q
from random import Random
import json,sys
import sympy as sp
from consensus import parse, compatible, solve as clique_solve
from multipartite import recognize_pages,solve,sign_exact


def independent_graph_property(edges,n):
    # For any three different vertices, compatibility must be transitive
    # within each connected incompatibility component.
    adj=[set() for _ in range(n)]
    for a,b in edges:adj[a].add(b);adj[b].add(a)
    comp={i:i for i in range(n)}
    def root(v):
        while comp[v]!=v:v=comp[v]
        return v
    for a,b in edges:
        u,v=root(a),root(b)
        if u!=v:comp[u]=v
    return all(a not in adj[c] if (b not in adj[a] and c not in adj[b]) else True
        for a,b,c in product(range(n),repeat=3) if len({a,b,c})==3 and root(a)==root(b)==root(c))


def sample_conflict_clades():
    # Connected K2,2: two nested clades per side, crossing across sides.
    return [frozenset(s) for s in ((0,1),(0,1,2),(0,3),(0,3,4))]


def data_for(clades,vs,weights):
    trees=[]
    for page,weight in zip(vs,weights):
        edges=[{'clade':sorted(s),'length':str(x)} for s,x in zip(clades[0] if len(trees)%2==0 else clades[1],page) if x]
        trees.append({'weight':str(weight),'splits':edges})
    return {'taxa':[0,1,2,3,4],'trees':trees}


def sqnorm(x): return sp.sqrt(sum(t*t for t in x))


def loss_at(trees,cs,coords,page):
    v=sp.Integer(0)
    for w,ss in trees:
        if ss is None: dist2=sum(z*z for z in coords)
        elif ss==page:dist2=sum((z-t)**2 for z,t in zip(coords,cs[ss]))
        else:dist2=(sqnorm(coords)+sqnorm(cs[ss]))**2
        v+=w*dist2
    return sp.expand(v)


def run():
    rng=Random(1931)
    counts={'graph_full_enumeration':0,'multipartite_fixture':0,
            'candidate_energy_checks':0,'rational_clique_compatibility':0,
            'perturbation_checks':0,'invalid_witness':0}
    for n in range(2,7):
        edges=list(combinations(range(n),2))
        if n==6: masks=rng.sample(range(1<<len(edges)),300)
        else: masks=range(1<<len(edges))
        for m in masks:
            E={edges[j] for j in range(len(edges)) if m>>j & 1}
            # The two formulations of complete multipartite are graph-theoretically equivalent.
            adj=[set() for _ in range(n)]
            for a,b in E: adj[a].add(b);adj[b].add(a)
            seen=set();works=True
            for start in range(n):
                if start in seen:continue
                stack=[start];seen.add(start);C=[]
                while stack:
                    v=stack.pop();C.append(v)
                    for u in adj[v]:
                        if u not in seen:seen.add(u);stack.append(u)
                for a,b,c in product(C,repeat=3):
                    if len({a,b,c})==3 and b not in adj[a] and c not in adj[b] and c in adj[a]:works=False
            assert works == independent_graph_property(E,n)
            counts['graph_full_enumeration']+=1
    cs=[sample_conflict_clades()[:2],sample_conflict_clades()[2:]]
    fixture=json.load(open('checks/multipartite-example.json'))
    r=solve(fixture)
    assert r['status']=='exact algebraic' and len(r['mean_splits'])==2
    assert sp.simplify(sp.sympify(r['mean_splits'][0]['length'])-sp.Rational(3,10)*(5-sp.sqrt(5)))==0
    counts['multipartite_fixture']+=1
    # Independent direct BHV formula on two-page orthant wedge. Sample vectors
    # in each page can have both coordinates nonzero; optimize over a grid of
    # exact rational candidate points without relying on solver internals.
    vecpool=[(sp.Integer(0),sp.Integer(0)),(sp.Integer(1),sp.Integer(0)),
            (sp.Integer(0),sp.Integer(2)),(sp.Integer(3),sp.Integer(4)),
            (sp.Integer(5),sp.Integer(12)),(sp.Integer(1),sp.Integer(2))]
    for rep in range(12):
        dat=[]
        for _ in range(rng.randrange(2,7)):
            p=rng.randrange(2); v=rng.choice(vecpool[1:]); w=sp.Integer(rng.randrange(1,5))
            dat.append((p,v,w))
        sample={'taxa':list(range(5)),'trees':[
            {'weight':str(w),'splits':[{'clade':sorted(s),'length':str(z)} for s,z in zip(cs[p],v) if z]}
            for p,v,w in dat]}
        result=solve(sample)
        assert result['status']=='exact algebraic'
        means={frozenset(t['clade']):sp.sympify(t['length']) for t in result['mean_splits']}
        selected=None;z=None
        for page in range(2):
            if any(s in means for s in cs[page]):
                assert selected is None
                selected=page;z=[means.get(s,sp.Integer(0)) for s in cs[page]]
        if selected is None:
            selected=0;z=[sp.Integer(0)]*2
        def obj(page,coords):
            out=sp.Integer(0)
            for p,v,w in dat:
                dist2=sum((a-b)**2 for a,b in zip(coords,v)) if p==page else (sqnorm(coords)+sqnorm(v))**2
                out+=w*dist2
            return sp.simplify(out)
        optimum=obj(selected,z)
        for page in range(2):
            for a,b in product(range(0,4),repeat=2):
                gap=sp.simplify(obj(page,[sp.Integer(a),sp.Integer(b)])-optimum)
                assert sign_exact(gap)>=0,(dat,page,a,b,gap,result)
                counts['candidate_energy_checks']+=1
        if rep<4:
            # Perturb every input vector by a small rational amount and check
            # the predicted one-Lipschitz perturbation of page margins.
            perturbed=[]
            for p,v,w in dat:
                vv=tuple(z+sp.Rational(rng.randrange(0,3),10) for z in v)
                perturbed.append((p,vv,w))
            for p in range(2):
                def margin(data):
                    V=[sum((w*v[i] for q,v,w in data if q==p),sp.Integer(0)) for i in (0,1)]
                    B=sum((w*sqnorm(v) for q,v,w in data if q!=p),sp.Integer(0))
                    return sp.simplify(sqnorm(V)-B)
                delta=sum((w*sqnorm([v[i]-vv[i] for i in (0,1)]) for (_,v,w),(_,vv,_) in zip(dat,perturbed)),sp.Integer(0))
                assert sign_exact(sp.simplify(delta-abs(margin(dat)-margin(perturbed))))>=0
                counts['perturbation_checks']+=1
    # Recover the original rational spider fast path on all clique examples.
    for rep in range(20):
        sample={'taxa':[0,1,2,3], 'trees':[]}
        for _ in range(3):
            s=[0,1] if rng.randrange(2) else [0,2]
            sample['trees'].append({'weight':str(rng.randrange(1,4)),'splits':[
                {'clade':s,'length':str(rng.randrange(1,7))}]})
        a=clique_solve(sample);b=solve(sample)
        assert a['status']=='exact' and b['status']=='exact algebraic'
        A={tuple(x['clade']):sp.Rational(x['length']) for x in a['mean_splits']}
        B={tuple(x['clade']):sp.sympify(x['length']) for x in b['mean_splits']}
        assert A==B,(A,B)
        counts['rational_clique_compatibility']+=1
    return counts

if __name__=='__main__':print(json.dumps(run(),indent=2))
