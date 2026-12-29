"""Exhaustive small DAG checks and a complete fibre of labelled spherical rotations."""
from collections import Counter
from itertools import combinations,permutations,product
from pathlib import Path
import json
import sys
import networkx as nx
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'algorithm'))
from terminal import graph_info,compress,augmented,verify_rotation,lift_rotation,contract_rotation,recognize


def cyclic(word):
    w=tuple(word)
    return min(w[j:]+w[:j] for j in range(len(w)))


def canonical(rotation):
    return tuple((v,cyclic(w)) for v,w in sorted(rotation.items()))


def candidates(edges):
    G=nx.Graph(edges)
    vertices=sorted(G)
    perms=[]
    for v in vertices:
        w=sorted(G[v])
        perms.append([(w[0],)+p for p in permutations(w[1:])])
    for choice in product(*perms):
        rot={v:list(w) for v,w in zip(vertices,choice)}
        if verify_rotation(edges,rot):
            yield rot


def check_fibre(data):
    comp, _, q, apex = compress(data)
    original = {canonical(r): r for r in candidates(augmented(data, apex))}
    compressed = {canonical(r): r for r in candidates(augmented(comp, apex))}
    assert original and compressed
    assert set(original) == {canonical(lift_rotation(data, r)) for r in compressed.values()}
    assert set(compressed) == {canonical(contract_rotation(data, r)) for r in original.values()}
    assert len(original) == len(compressed)
    for key, r in original.items():
        p = contract_rotation(data, r)
        assert canonical(lift_rotation(data, p)) == key
        assert cyclic([q[v] for v in r[apex]]) == cyclic(p[apex])
        mirror = {v: list(reversed(w)) for v, w in r.items()}
        mirror_projected = {v: list(reversed(w)) for v, w in p.items()}
        assert canonical(contract_rotation(data, mirror)) == canonical(mirror_projected)


def clusters(data):
    _,_,out,order=graph_info(data);C={}
    for v in reversed(order):
        if out[v]:C[v]=frozenset().union(*(C[w] for w in out[v]))
        else:C[v]=frozenset((data['leaves'].index(v),))
    return frozenset(C.values())


def pyramid(C,n):
    if any(a&b and (a&b) not in C for a in C for b in C):return False
    for order in permutations(range(n)):
        if all(max(order.index(x) for x in c)-min(order.index(x) for x in c)+1==len(c) for c in C):
            return True
    return False


def normal(data):
    verts,par,out,_=graph_info(data)
    if any(out[v] and all(len(par[w])>1 for w in out[v]) for v in verts):return False
    # Check for a second directed path with the tested arc removed.
    G=nx.DiGraph(data['arcs'])
    for u,v in data['arcs']:
        G.remove_edge(u,v)
        alt=nx.has_path(G,u,v)
        G.add_edge(u,v)
        if alt:return False
    return True


def check(data,counts):
    comp,chains,q,apex=compress(data)
    assert clusters(data)==clusters(comp)
    assert comp==compress(comp)[0]
    original=nx.Graph(augmented(data,apex))
    check0,original_emb=nx.check_planarity(original)
    actual=recognize(data)
    assert actual['terminal_planar']==check0
    counts['DAGs']+=1
    if any(len(c)>1 for c in chains.values()):counts['nontrivial_compressions']+=1
    if normal(data):
        counts['normal']+=1
        assert check0==pyramid(clusters(data),len(data['leaves']))
    if not check0:
        counts['nonplanar']+=1;return
    r0={v:list(original_emb.neighbors_cw_order(v)) for v in original_emb}
    projected=contract_rotation(data,r0)
    assert verify_rotation(augmented(comp,apex),projected)
    assert canonical(lift_rotation(data,projected))==canonical(r0)
    r1=actual['compressed_rotation'];expanded=actual['rotation']
    assert canonical(contract_rotation(data,expanded))==canonical(r1)
    if comp['root'] not in comp['leaves']:
        assert cyclic([q[v] for v in expanded[apex]])==cyclic(r1[apex])


def no_crossings(coords,edges):
    def turn(a,b,c):
        return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    for (a,b),(c,d) in combinations(edges,2):
        if {a,b}&{c,d}:continue
        A,B,C,D=[coords[v] for v in (a,b,c,d)]
        def across(a,b,c,d):
            return turn(a,b,c)*turn(a,b,d)<=0 and turn(c,d,a)*turn(c,d,b)<=0
        def overlap(i):
            return max(min(A[i],B[i]),min(C[i],D[i]))<=min(max(A[i],B[i]),max(C[i],D[i]))
        assert not (overlap(0) and overlap(1) and across(A,B,C,D))


if __name__=='__main__':
    counts=Counter()
    for n in range(1,7):
        potential=list(combinations(range(n),2))
        masks=range(1<<len(potential))
        for mask in masks:
            arcs=[e for i,e in enumerate(potential) if mask>>i&1]
            if set(v for _,v in arcs)!=set(range(1,n)):continue
            leaves=sorted(set(range(n))-{u for u,_ in arcs})
            check({'arcs':arcs,'leaves':leaves,'root':0},counts)
    base=json.loads((Path(__file__).resolve().parents[1]/'algorithm/example.json').read_text())
    check(base,counts)
    check_fibre(base)
    unary_reticulate = {'root': 9, 'leaves': [3, 4, 7], 'arcs': [*base['arcs'], [9, 0], [8, 7]]}
    check_fibre(unary_reticulate)
    assert not verify_rotation([(0, 1), (2, 3)], {0: [1], 1: [0], 2: [3], 3: [2]})
    assert not verify_rotation([(0, 0)], {0: [0]})
    assert not verify_rotation([(0, 1), (1, 0)], {0: [1], 1: [0]})
    print('Complete rotation fibres, mirror reversals and terminal orders agree.')
    # A normal network with a K3,3 core and three eligible reticulation-to-leaf arcs.
    arcs=[(0,i) for i in (1,2,3)]+[(i,j) for i in (1,2,3) for j in (4,5,6)]
    arcs += [(i,i+6) for i in (1,2,3,4,5,6)]
    neg={'root':0,'arcs':arcs,'leaves':list(range(7,13))}
    assert normal(neg)
    cert=recognize(neg,obstruction=True)
    assert not cert['terminal_planar'] and not nx.check_planarity(nx.Graph(cert['compressed_obstruction']))[0]
    check(neg,counts)
    example=recognize(base,drawing=True)
    no_crossings(example['drawing']['reference_positions'],augmented(base,example['apex']))
    print('Exact grid segments checked; inverse-apex formula gives the terminal drawing.')
    print(dict(counts))
