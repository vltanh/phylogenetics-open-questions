#!/usr/bin/env python3
"""Exact bounded-rate rooting for a positive weighted tree (rational arithmetic)."""
from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction as Q
import argparse
import json

@dataclass(eq=False)
class Term:
    kind: str
    children: tuple = ()
    length: Q = Q(0)
    endpoints: tuple = ()

@dataclass(frozen=True)
class Summary:
    near: Q
    far: Q
    need: Q

LEAF = Summary(Q(0), Q(0), Q(1))

def extend(length, s):
    return Summary(length+s.near, length+s.far, s.need)

def merge(a, b):
    near, far = min(a.near,b.near), max(a.far,b.far)
    assert near > 0
    return Summary(near,far,max(a.need,b.need,far/near))

def validate(edges):
    g = {}
    for u,v,l in edges:
        l = Q(l)
        if u==v or l<=0: raise ValueError('Distinct endpoints and positive lengths required')
        g.setdefault(u,[]).append((v,l)); g.setdefault(v,[]).append((u,l))
    if len(edges) != len(g)-1 or not edges: raise ValueError('Expected a nonempty tree')
    seen=set(); stack=[edges[0][0]]
    while stack:
        u=stack.pop()
        if u in seen: continue
        seen.add(u); stack.extend(v for v,_ in g[u] if v not in seen)
    if len(seen)!=len(g): raise ValueError('Expected a connected tree')
    return g

def component(g,start,blocked):
    parent={start:blocked}; order=[start]
    for u in order:
        for v,_ in g[u]:
            if v!=parent[u]: parent[v]=u; order.append(v)
    terms={}
    for u in reversed(order):
        branches=[Term('stem',(terms[v],),l,(u,v)) for v,l in g[u] if v!=parent[u]]
        if not branches: terms[u]=Term('leaf',endpoints=(u,))
        else:
            t=branches[0]
            for b in branches[1:]: t=Term('fork',(t,b))
            terms[u]=t
    return terms[start]

def cached(t):
    stats={}; stack=[(t,False)]
    while stack:
        q,done=stack.pop()
        if not done:
            stack.append((q,True)); stack.extend((c,False) for c in q.children)
        elif q.kind=='leaf': stats[q]=LEAF
        elif q.kind=='stem': stats[q]=extend(q.length,stats[q.children[0]])
        else: stats[q]=merge(*(stats[c] for c in q.children))
    return stats

def position(L,a,b): return max(Q(0),min(L,(L+b-a)/2))

def edge_result(L,a,b,endpoints):
    x=position(L,a.near,b.near)
    near=min(a.near+x,b.near+L-x)
    far=max(a.far+x,b.far+L-x)
    assert near>0
    return {'edge':endpoints,'length':L,'offset':x,'rate':max(a.need,b.need,far/near),
            'left':a,'right':b}

def root_tree(edges):
    g=validate(edges); u,v,L=edges[0]; L=Q(L)
    a,b=component(g,u,v),component(g,v,u)
    ca,cb=cached(a),cached(b); stats=ca|cb
    results=[edge_result(L,ca[a],cb[b],(u,v))]
    stack=[(a,extend(L,cb[b])),(b,extend(L,ca[a]))]
    while stack:
        t,out=stack.pop()
        if t.kind=='leaf': continue
        if t.kind=='stem':
            child=t.children[0]; p,q=t.endpoints
            results.append(edge_result(t.length,stats[child],out,(q,p)))
            stack.append((child,extend(t.length,out)))
        else:
            a,b=t.children
            stack.append((a,merge(out,stats[b])))
            stack.append((b,merge(out,stats[a])))
    assert len(results)==len(edges)
    best=min(results,key=lambda z:z['rate'])
    best=dict(best); best['ages']=date_witness(edges,best['edge'],best['offset'],best['rate'])
    return best,results

def root_graph(edges,edge,x):
    g=validate(edges); u,v=edge; length=next(l for w,l in g[u] if w==v)
    assert 0<=x<=length
    root=object()
    g[u]=[(w,l) for w,l in g[u] if w!=v]+[(root,x)]
    g[v]=[(w,l) for w,l in g[v] if w!=u]+[(root,length-x)]
    g[root]=[(u,x),(v,length-x)]
    return g,root

def date_witness(edges,edge,x,R):
    g,root=root_graph(edges,edge,x); parent={root:None}; lengths={}; order=[root]
    for u in order:
        for v,l in g[u]:
            if v!=parent[u]: parent[v]=u; lengths[v]=l; order.append(v)
    near={}; far={}
    for u in reversed(order):
        cc=[(v,l) for v,l in g[u] if v!=parent[u]]
        if not cc: near[u]=far[u]=Q(0)
        else:
            near[u]=min(l+near[v] for v,l in cc)
            far[u]=max(l+far[v] for v,l in cc)
    ages={root:near[root]}
    for u in order[1:]: ages[u]=max(far[u]/R,ages[parent[u]]-lengths[u])
    for u in order[1:]:
        dt=ages[parent[u]]-ages[u]; l=lengths[u]
        assert dt<=l and l<=R*dt
        if not [v for v,_ in g[u] if v!=parent[u]]: assert ages[u]==0
    return {'ROOT' if u is root else str(u):h for u,h in ages.items()}

def feasible_interval(L,a,b,R):
    if R<max(a.need,b.need,1): return None
    if R==1:
        if a.far!=a.near or b.far!=b.near: return None
        x=(L+b.near-a.near)/2
        return (x,x) if 0<=x<=L else None
    lower=max(Q(0),(a.far-R*a.near)/(R-1),(b.far+L-R*a.near)/(R+1))
    upper=min(L,L-(b.far-R*b.near)/(R-1),(R*(b.near+L)-a.far)/(R+1))
    return (lower,upper) if lower<=upper else None

def json_value(v):
    if isinstance(v,Q):return str(v)
    if isinstance(v,Summary):return {'near':str(v.near),'far':str(v.far),'need':str(v.need)}
    if isinstance(v,dict):return {str(k):json_value(w) for k,w in v.items()}
    if isinstance(v,(tuple,list)):return [json_value(w) for w in v]
    return v

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('input',help='JSON with edges: [[node,node,positive rational length],...]')
    p.add_argument('--rate',help='Report every feasible root interval at this rational rate bound')
    args=p.parse_args(); obj=json.load(open(args.input)); best,rr=root_tree(obj['edges'])
    out={'optimum':best,'edge_count':len(rr)}
    if args.rate:
        R=Q(args.rate)
        out['feasible_roots']=[{'edge':r['edge'],'interval':z} for r in rr
            if (z:=feasible_interval(r['length'],r['left'],r['right'],R)) is not None]
    print(json.dumps(json_value(out),indent=2))
