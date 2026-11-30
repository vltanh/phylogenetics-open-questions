#!/usr/bin/env python3
"""Exact checks independent of the Lean recurrence.  No floating-point tolerances."""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import json
import re

ROWS = [[2, 0, 1, 1, 0, 1, 1, 2, 2, 0], [2, 1, 0, 1, 1, 0, 1, 2, 0, 2], [2, 1, 1, 0, 1, 1, 0, 0, 2, 2], [2, 0, 0, 2, 1, 1, 0, 2, 1, 1], [2, 0, 2, 0, 1, 0, 1, 1, 2, 1], [2, 2, 0, 0, 0, 1, 1, 1, 1, 2], [2, 1, 1, 0, 0, 0, 2, 2, 1, 1], [2, 1, 0, 1, 0, 2, 0, 1, 2, 1], [2, 0, 1, 1, 2, 0, 0, 1, 1, 2]]


def rank(a):
    a = [[Q(x) for x in r] for r in a]
    r = 0
    for c in range(len(a[0]) if a else 0):
        k = next((k for k in range(r, len(a)) if a[k][c]), None)
        if k is None:
            continue
        a[r], a[k] = a[k], a[r]
        z = a[r][c]
        a[r] = [v / z for v in a[r]]
        for k in range(len(a)):
            if k != r and a[k][c]:
                z = a[k][c]
                a[k] = [x-z*y for x,y in zip(a[k],a[r])]
        r += 1
        if r == len(a):
            break
    return r


def edges(n):
    return list(combinations(range(n), 2))


def expand(v, p, n):
    old = dict(zip(edges(n), v))
    result = []
    for i,j in edges(n+1):
        if j == n:
            result.append(Q(1) if i == p else old[tuple(sorted((i,p)))]/2)
        elif p in (i,j):
            result.append(old[i,j]/2)
        else:
            result.append(old[i,j])
    return tuple(result)


def base_graph(cherry, central):
    """Cycle v0-v1-v2-v3; cherry at v0, central leaf at v2."""
    others = sorted(set(range(5)) - set(cherry) - {central})
    es = {frozenset((f'v{i}', f'v{(i+1)%4}')) for i in range(4)}
    es |= {frozenset(('v0','t')), frozenset(('t',cherry[0])),
           frozenset(('t',cherry[1])), frozenset(('v2',central)),
           frozenset(('v1',others[0])), frozenset(('v3',others[1]))}
    return es


def grow_graph(es,p,n):
    es = set(es)
    old = next(e for e in es if p in e)
    parent = next(iter(old-{p}))
    es.remove(old)
    t = f'g{n}'
    es |= {frozenset((parent,t)),frozenset((t,p)),frozenset((t,n))}
    return es


def reachable(es,start):
    seen={start};todo=[start]
    while todo:
        x=todo.pop()
        for e in es:
            if x in e:
                for y in e:
                    if y not in seen:
                        seen.add(y);todo.append(y)
    return seen


def graph_point(es,n):
    """Direct source definition y_ij=2^{-b_ij}, or zero at opposite cycle blocks."""
    verts=set().union(*es)
    assert len(reachable(es,next(iter(verts))))==len(verts)
    deg={v:sum(v in e for e in es) for v in verts}
    assert all(deg[v]==1 if isinstance(v,int) else deg[v]==3 for v in verts)
    assert set(v for v in verts if isinstance(v,int))==set(range(n))
    cuts=[]; cycle=[]
    for e in es:
        u=next(iter(e))
        side=reachable(es-{e},u)
        if len(side)<len(verts):
            if all(not isinstance(v,int) for v in e): cuts.append(side)
        else:
            cycle.append(e)
    assert len(cycle)==4
    assert len(cuts)==n-4
    cycleverts=set().union(*cycle)
    assert len(cycleverts)==4
    attachments={v:reachable(es-set(cycle),v) for v in cycleverts}
    at={i:next(v for v in cycleverts if i in attachments[v]) for i in range(n)}
    out=[]
    for i,j in edges(n):
        adjacent=at[i]==at[j] or frozenset((at[i],at[j])) in cycle
        b=sum((i in S)!=(j in S) for S in cuts)
        out.append(Q(1,2**b) if adjacent else Q(0))
    return tuple(out)


def verify():
    base=[tuple(Q(x,2) for x in r) for r in ROWS]
    specs=[((0,1),c) for c in (2,3,4)]
    specs += [(c,a) for a in (0,1) for c in combinations((2,3,4),2)]
    graphs=[base_graph(c,s) for c,s in specs]
    for i,G in enumerate(graphs):
        assert graph_point(G,5)==base[i]
        # Independent source formula: sum the two consistent circular orders.
        (a,b),c=specs[i]
        u,v=sorted(set(range(5))-{a,b,c})
        cycles=[(a,b,u,c,v),(b,a,u,c,v)]
        incidence=[{frozenset((z[j],z[(j+1)%5])) for j in range(5)} for z in cycles]
        assert [sum(frozenset(e) in z for z in incidence) for e in edges(5)]==ROWS[i]
    assert rank([[*v,1] for v in base])==5
    assert rank([[v[j]-base[0][j] for j in range(10)] for v in base])==4
    # All row sums and distinguished coordinates are checked in exact arithmetic.
    for v in base:
        d=dict(zip(edges(5),v))
        assert d[0,1]==1
        assert all(sum(x for e,x in d.items() if i in e)==2 for i in range(5))
    # Reproduce the four elimination certificates printed in the paper.
    diffs=[[Q(x-y) for x,y in zip(r,ROWS[0])] for r in ROWS[1:]]
    coeffs=[[-2,-1,1,2],[-1,-2,2,1],[-1,1,-1,-2],[1,-1,-2,-1]]
    targets=[[0,-1,1,0,0,0,0,0,1,-1], [0,-1,0,1,0,0,0,1,0,-1],
             [0,0,0,0,-1,1,0,0,1,-1], [0,0,0,0,-1,0,1,1,0,-1]]
    for coeff,target in zip(coeffs,targets):
        assert [sum(coeff[i]*diffs[i][j] for i in range(4))/3 for j in range(10)]==target
    # N=4: the STSP upperface is an edge; the tree upperface is a vertex.
    matchings=[{frozenset((0,p)),frozenset(set(range(4))-{0,p})} for p in (1,2,3)]
    tours=[tuple(Q(frozenset(e) not in matching) for e in edges(4)) for matching in matchings]
    trees=[tuple(Q(1) if frozenset(e) in matching else Q(1,2) for e in edges(4)) for matching in matchings]
    assert rank([[*v,1] for v in tours])-1==2
    assert rank([[*v,1] for v in tours if v[0]==1])-1==1
    assert rank([[*v,1] for v in trees])-1==2
    assert rank([[*v,1] for v in trees if v[0]==1])-1==0
    # Exact rank-five linear system for the six-variable local lifting lemma.
    local=[
      [1,-1,0,0,-2,2], [1,0,-2,-1,0,2],
      [1,-2,0,0,-1,2], [1,0,-1,-2,0,2],
      [2,-1,0,0,-2,1], [2,0,-1,-2,0,1],
    ]
    assert rank(local)==5
    assert all(sum(r)==0 for r in local)
    # The expanded rows have exactly the predicted affine dimensions for n=6,7,8.
    family=set(base); ranks={5:4}
    for n in range(5,8):
        family={expand(v,p,n) for v in family for p in range(2,n)}
        ranks[n+1]=rank([[*v,1] for v in family])-1
        assert ranks[n+1]==(n+1)*n//2-(n+1)-1
    # Independently validate the graph/coordinate bridge through nine leaves.
    graph_checks=0
    for G0,v0 in zip(graphs,base):
        G,v=G0,v0
        for n in range(5,9):
            for p in range(2,n):
                assert graph_point(grow_graph(G,p,n),n+1)==expand(v,p,n)
                graph_checks+=1
            p=2+(n-5)%(n-2)
            G=grow_graph(G,p,n);v=expand(v,p,n)
    # Verify Lean base table has not diverged from independently generated vectors.
    source=(Path(__file__).parents[1]/'lean/UpperFacets/Defs.lean').read_text()
    parsed=[[int(x) for x in row.split(',')] for row in re.findall(r'!\[([0-2](?:,[0-2]){9})\]',source)]
    assert parsed==ROWS
    result={'base_networks':9,'independent_circle_sums':9,'base_affine_dimension':4,
            'displayed_elimination_identities':4,'four_label_boundary_face_dimensions':{'k0':1,'k1':0},
            'local_lifting_rank':5,
            'expansion_affine_dimensions':ranks,'independent_graph_expansion_checks':graph_checks,
            'arithmetic':'exact fractions','lean_compilation':'not run'}
    print(json.dumps(result,indent=2))
    return result


if __name__=='__main__': verify()
