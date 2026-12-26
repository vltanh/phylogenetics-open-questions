#!/usr/bin/env python3
"""Independent exact checks. No Lean compilation or kernel claims."""
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import argparse, json, random

L=[frozenset((0,1)),frozenset((0,2)),frozenset((1,2))]
R=[frozenset((4,5)),frozenset((3,5)),frozenset((3,4))]
A=(0,0); B=(1,1); C=(1,0); D=(0,1)

def cuts(shape):
    return [frozenset((i,)) for i in range(6)]+[L[shape[0]],frozenset((0,1,2)),R[shape[1]]]

def moment(shape,p,S):
    z=F(1)
    for e,T in zip(p,cuts(shape)):
        if len(T&S)%2: z*=e
    return z

def obs(shape,p):
    l=[moment(shape,p,s) for s in L]; r=[moment(shape,p,s) for s in R]
    m=[[moment(shape,p,s|t) for t in R] for s in L]
    z=moment(shape,p,frozenset((0,5)))
    return l,r,m,z

def mixture(w,a,b):
    l=[w*x+(1-w)*y for x,y in zip(a[0],b[0])]
    r=[w*x+(1-w)*y for x,y in zip(a[1],b[1])]
    m=[[w*a[2][i][j]+(1-w)*b[2][i][j] for j in range(3)] for i in range(3)]
    return l,r,m,w*a[3]+(1-w)*b[3]

def score(M): return M[0][0]+M[1][1]-M[0][1]-M[1][0]
def gaps(o):
    l,r,m,z=o
    return [l[0]-l[2],l[1]-l[2],r[0]-r[2],r[1]-r[2],score(m),l[2]-z,r[2]-z]
def radius(o): return min(g/d for g,d in zip(gaps(o),[2,2,2,2,4,2,2]))
def certificate(o): return all(x>0 for x in gaps(o))

def central(shape,a,b,u,v,h):
    assert 0<h<u<a<1 and 0<h<v<b<1
    p=[a,u if shape[0] else a,a if shape[0] else u,
       b if shape[1] else v,v if shape[1] else b,b,u/a,h*h/(u*v),v/b]
    assert all(0<x<1 for x in p)
    return p

def graph(shape):
    # Internal vertices: 6 left cherry,7 left middle,8 right middle,9 right cherry.
    lc=L[shape[0]]; rc=R[shape[1]]
    ed=[]
    for i in range(6):
        ed.append((i,6 if i in lc else 7 if i<3 else 9 if i in rc else 8))
    return ed+[(6,7),(7,8),(8,9)]

def clock_at(shape,rootkind,rootindex,seed):
    """Exact positive clock tree with root on any edge or internal vertex."""
    rng=random.Random(seed); edges=graph(shape); adj={i:[] for i in range(11)}
    root=rootindex if rootkind=='vertex' else 10
    for k,(a,b) in enumerate(edges):
        if rootkind=='edge' and k==rootindex:
            adj[a].append(root);adj[root].append(a);adj[b].append(root);adj[root].append(b)
        else:adj[a].append(b);adj[b].append(a)
    heights={};par={root:None}
    def visit(x,p):
        children=[y for y in adj[x] if y!=p]
        for y in children:par[y]=x;visit(y,x)
        heights[x]=0 if x<6 else max(heights[y] for y in children)+rng.randint(1,3)
    visit(root,None)
    rho=F(2,3)
    out=[]
    for k,(a,b) in enumerate(edges):
        length=2*heights[root]-heights[a]-heights[b] if rootkind=='edge' and k==rootindex else abs(heights[a]-heights[b])
        assert length>0
        out.append(rho**length)
    return out

def ultra(a,b,c): return sorted([a,b,c])[0]==sorted([a,b,c])[1]
def clock_check(shape,p):
    for i,j,k in combinations(range(6),3):
        assert ultra(moment(shape,p,{i,j}),moment(shape,p,{i,k}),moment(shape,p,{j,k}))

def actual_law(shape,p):
    # Root at vertex 7; reversibility makes this independent of the clock root.
    edges=graph(shape);adj={i:[] for i in range(10)}
    for e,(a,b) in enumerate(edges):adj[a].append((b,e));adj[b].append((a,e))
    paths={7:[]};todo=[7]
    for a in todo:
        for b,e in adj[a]:
            if b not in paths:paths[b]=paths[a]+[e];todo.append(b)
    law={s:F(0) for s in product((-1,1),repeat=6)}
    for signs in product((-1,1),repeat=9):
        mass=F(1)
        for x,t in zip(p,signs):mass*=(1+x*t)/2
        leaves=tuple(__import__('math').prod(signs[e] for e in paths[i]) for i in range(6))
        law[leaves]+=mass/2;law[tuple(-x for x in leaves)]+=mass/2
    assert sum(law.values())==1 and all(x>0 for x in law.values())
    return law

def run():
    rng=random.Random(20261129); nsource=nclock=nreject=nfour=nnoise=nprob=0
    for shape in [A,B,C,D]:
        for seed in range(3):
            p=[F(rng.randint(1,8),10) for _ in range(9)]
            o=obs(shape,p)
            for i,j in product(range(3),repeat=2):
                assert o[2][i][j]==o[0][i]*o[1][j];nfour+=1
            if seed==0:
                law=actual_law(shape,p)
                for n in (0,2,4,6):
                    for ss in combinations(range(6),n):
                        value=sum(mass*__import__('math').prod(state[i] for i in ss) for state,mass in law.items())
                        assert value==moment(shape,p,frozenset(ss));nprob+=1
    examples=[]
    for k in range(120):
        vals=[]
        for _ in range(2):
            h,u,a=sorted(F(v,30) for v in rng.sample(range(1,29),3))
            h2,v,b=sorted(F(v,30) for v in rng.sample(range(1,29),3))
            h=min(h,h2)/2
            vals.append((a,b,u,v,h))
        p=central(A,*vals[0]);q=central(B,*vals[1]);w=F(rng.randint(1,19),20)
        o=mixture(w,obs(A,p),obs(B,q))
        assert certificate(o) and radius(o)>0;nsource+=1
        clock_check(A,p);clock_check(B,q)
        examples.append(o)
    roots=[('edge',i) for i in range(9)]+[('vertex',i) for i in range(6,10)]
    for a,b in product(range(len(roots)),repeat=2):
        p=clock_at(C,*roots[a],300+a);q=clock_at(D,*roots[b],700+b)
        clock_check(C,p);clock_check(D,q);nclock+=2
        for w in [F(1,5),F(1,2),F(4,5)]:
            o=mixture(w,obs(C,p),obs(D,q));assert not certificate(o);nreject+=1
    o=examples[0]; e=radius(o)/2
    for sg in product((-1,1),repeat=11):
        l=[o[0][i]+sg[i]*e for i in range(3)];r=[o[1][i]+sg[i+3]*e for i in range(3)]
        m=[row[:] for row in o[2]]
        for k,(i,j) in enumerate([(0,0),(0,1),(1,0),(1,1)]):m[i][j]+=sg[k+6]*e
        assert certificate((l,r,m,o[3]+sg[10]*e));nnoise+=1
    # A scalar-rate mixture inside a class invalidates even-even factorization.
    p=central(A,F(4,5),F(3,4),F(1,2),F(2,5),F(1,5))
    r=mixture(F(1,2),obs(A,p),obs(A,[x*x for x in p]))
    assert r[2][0][0]!=r[0][0]*r[1][0]
    result={'central_source_fixtures':nsource,'clock_parameter_checks':nclock,
      'crossed_clock_mixtures_rejected':nreject,'factorization_identities':nfour,
      'independent_flip_law_even_moments':nprob,'eleven_coordinate_noise_corners':nnoise,
      'within_class_rate_mixture_boundary':True,'lean_compilation':'not run'}
    print(json.dumps(result,indent=2))
    return result

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--input',type=Path);args=ap.parse_args()
    if args.input:
        d=json.loads(args.input.read_text());o=([F(x) for x in d['L']],[F(x) for x in d['R']],
            [[F(x) for x in row] for row in d['M']],F(d['z']))
        print(json.dumps({'excludes_crossed_clock_pair':certificate(o),
            'strict_uniform_error_radius':str(radius(o)),
            'gaps':[str(x) for x in gaps(o)]},indent=2))
    else:run()
