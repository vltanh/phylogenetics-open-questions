"""Exact algebraic BHV Fréchet mean for complete-multipartite incompatibility components.

Requires sympy for exact radicals. The number of algebraic operations is polynomial;
no polynomial Turing-bit bound is claimed for comparisons of radical sums.
The rational clique-only fast path is in consensus.py (standard library only).
"""
from __future__ import annotations
from itertools import combinations
import json,sys
import sympy as sp
from consensus import compatible,parse,graph_components


def split_graph(trees):
    clades=sorted(set().union(*(set(d) for _,d in trees)),key=lambda c:(len(c),tuple(sorted(c))))
    adj=[set() for _ in clades]
    for i,j in combinations(range(len(clades)),2):
        if not compatible(clades[i],clades[j]):
            adj[i].add(j);adj[j].add(i)
    return clades,adj,graph_components(clades,adj)


def recognize_pages(trees):
    clades,adj,components=split_graph(trees)
    groups=[]
    for component in components:
        comp=set(component)
        complement=[{j for j in comp if j!=i and j not in adj[i]} if i in comp else set()
                    for i in range(len(clades))]
        pages=[]
        unseen=set(comp)
        while unseen:
            v=min(unseen);unseen.remove(v);queue=[v];page=[]
            while queue:
                u=queue.pop();page.append(u)
                for z in sorted(complement[u] & unseen):
                    unseen.remove(z);queue.append(z)
            pages.append(sorted(page))
        for page in pages:
            for a,b in combinations(page,2):
                if b in adj[a]:
                    # Shortest path in compatibility graph from a to b => failure of transitivity.
                    layer=[(a,[a])];seen={a};path=None
                    while layer and path is None:
                        u,P=layer.pop(0)
                        for v in sorted(complement[u]):
                            if v==b:path=P+[b];break
                            if v not in seen:seen.add(v);layer.append((v,P+[v]))
                    assert path and len(path)>=3
                    # Using the final two edges of a shortest path, its last three vertices
                    # have compatible consecutive pairs and incompatible outer pair.
                    x,y,z=path[-3:]
                    assert y not in adj[x] and z not in adj[y] and z in adj[x]
                    return {'supported':False,'witness':[clades[v] for v in (x,y,z)],
                            'reason':'compatible(A,B), compatible(B,C), incompatible(A,C)'}
        groups.append(pages)
    # Each pair across distinct pages in same conflict component must be adjacent.
    for pages in groups:
        for A,B in combinations(pages,2):
            for a in A:
                for b in B:
                    assert b in adj[a]
    return {'supported':True,'clades':clades,'adj':adj,'groups':groups}


def sign_exact(x):
    x=sp.simplify(x)
    if x.is_positive:return 1
    if x.is_negative:return -1
    if x.is_zero:return 0
    equals=x.equals(0)
    if equals:return 0
    if equals is False:
        # Certified algebraic real comparison via root isolators where supported.
        try:
            v=sp.AlgebraicNumber(x)
            cmp=x>0
            if cmp in (sp.S.true, sp.S.false): return 1 if cmp else -1
        except (ValueError, TypeError, NotImplementedError):pass
    raise ValueError('Exact radical sign could not be certified; do not infer from floats: '+str(x))


def solve(data):
    taxa,trees=parse(data)
    rc=recognize_pages(trees)
    if not rc['supported']:
        return {'status':'outside complete-multipartite class',
                'witness':[sorted(s) for s in rc['witness']], 'reason':rc['reason']}
    W=sum((w for w,_ in trees),0)
    means=[];certs=[]
    for pages in rc['groups']:
        pages=[[rc['clades'][v] for v in p] for p in pages]
        amplitudes=[]; sum_norm=[]
        for page in pages:
            v=[sum((sp.Rational(w.numerator,w.denominator)*sp.Rational(d.get(s,0).numerator,d.get(s,0).denominator)
                    for w,d in trees),sp.Integer(0)) for s in page]
            A=sp.sqrt(sum(t*t for t in v))
            amplitudes.append((v,A))
            L=sp.Integer(0)
            for w,d in trees:
                xi=[sp.Rational(d.get(s,0).numerator,d.get(s,0).denominator) for s in page]
                norm=sp.sqrt(sum(t*t for t in xi))
                L+=sp.Rational(w.numerator,w.denominator)*norm
            sum_norm.append(L)
        # By compatibility of each observed tree, at most one page has a nonzero vector.
        Ltot=sum(sum_norm)
        h=[sp.simplify(A-(Ltot-L)) for (v,A),L in zip(amplitudes,sum_norm)]
        winners=[j for j,t in enumerate(h) if sign_exact(t)>0]
        if len(winners)>1:raise AssertionError('two winning pages impossible')
        j=winners[0] if winners else None
        if j is not None:
            v,A=amplitudes[j]
            for s,vs in zip(pages[j],v):
                length=sp.simplify(h[j]*vs/(sp.Rational(W.numerator,W.denominator)*A))
                if sign_exact(length)>0:means.append({'clade':sorted(s),'length':str(length)})
        certs.append({'pages':[[sorted(c) for c in p] for p in pages],
                      'norm_aggregates':[str(A) for v,A in amplitudes],
                      'page_length_masses':[str(t) for t in sum_norm],
                      'dominance_margins':[str(t) for t in h],
                      'selected_page':j})
    return {'status':'exact algebraic','taxa':sorted(taxa),'total_weight':str(W),
            'mean_splits':sorted(means,key=lambda x:(len(x['clade']),x['clade'])),
            'components':certs,
            'model':'complete multipartite conflict components; each component is wedge of Euclidean orthants',
            'complexity_note':'polynomial algebraic operation count; no polynomial Turing-bit radical-sign guarantee'}

if __name__=='__main__':
    print(json.dumps(solve(json.load(sys.stdin)),indent=2))
