#!/usr/bin/env python3
"""Independent glued-grid BFS, exact rank-slack identities, and tie checks."""
from collections import deque
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from pathlib import Path
from random import Random
import json
from tspace_l1 import (solve, TreeState, transform, round_grid, floor_times,
                       rank_slack, euclidean_certificate)
from reference_dct import distance as dct_distance


def canonical(t):
    if isinstance(t,int):return t
    h,a,b=t;a,b=canonical(a),canonical(b)
    return (h,a,b) if repr(a)<repr(b) else (h,b,a)


def ranked_trees(n):
    out=set()
    def build(forest,k):
        if len(forest)==1:out.add(canonical(forest[0]));return
        for i,j in combinations(range(len(forest)),2):
            build([t for r,t in enumerate(forest) if r not in (i,j)]
                  +[(k,forest[i],forest[j])],k+1)
    build(list(range(n)),1)
    return sorted(out,key=repr)


def retime(t,profile):
    if isinstance(t,int):return t
    h,a,b=t;return (profile[h-1],retime(a,profile),retime(b,profile))


def physical_key(t):
    """Independent contraction of all zero internal edges."""
    def visit(t,parent=None):
        if isinstance(t,int):return 1<<t,[]
        h,a,b=t;ma,ka=visit(a,h);mb,kb=visit(b,h);m=ma|mb
        return m,ka+kb+([(m,h)] if parent is None or h<parent else [])
    return tuple(sorted(visit(t)[1]))


def grid_graph(n,H):
    """All chambers and weak integer clocks, glued by contracted raw trees.

    Only within-chamber unit coordinate moves are added. Shared zero-time faces
    become identical vertices through physical_key, independently of FindPath.
    """
    examples={};edges=set()
    for topology in ranked_trees(n):
        for p in combinations_with_replacement(range(H+1),n-1):
            t=retime(topology,p);key=physical_key(t);examples.setdefault(key,t)
            for j in range(n-1):
                for step in (-1,1):
                    q=list(p);q[j]+=step
                    if 0<=q[j]<=H and all(q[k]<=q[k+1] for k in range(n-2)):
                        key2=physical_key(retime(topology,q))
                        edges.add((key,key2))
    keys=list(examples);ids={k:i for i,k in enumerate(keys)}
    adj=[set() for _ in keys]
    for a,b in edges:adj[ids[a]].add(ids[b])
    return [examples[k] for k in keys],adj


def check_glued_grids():
    cases=[]
    for n,H in [(2,4),(3,4),(4,3)]:
        trees,adj=grid_graph(n,H);pairs=0
        for i,t in enumerate(trees):
            ds={i:0};queue=deque([i])
            while queue:
                x=queue.popleft()
                for y in adj[x]:
                    if y not in ds:ds[y]=ds[x]+1;queue.append(y)
            assert len(ds)==len(trees)
            for j in range(i,len(trees)):
                r=trees[j];got=solve(t,r,witness=True,check=True)
                assert got.distance==ds[j],(t,r,got.distance,ds[j])
                cur=TreeState(t);cost=Fraction(0)
                for move in got.moves:
                    before=cur.key(contracted=True)
                    cost+=cur.apply(move,check=True)
                    if move.kind!='length':assert before==cur.key(contracted=True)
                assert cost==got.distance
                assert cur.key(contracted=True)==TreeState(r).key(contracted=True)
                pairs+=1
        cases.append({'taxa':n,'maximum_height':H,'physical_vertices':len(trees),
                      'undirected_edges':sum(map(len,adj))//2,'all_pairs':pairs})
    return cases


def check_slack_and_rounding():
    rng=Random(20261130);cases=0
    for n in range(2,9):
        tops=ranked_trees(n) if n<=5 else None
        def random_topology():
            if tops:return rng.choice(tops)
            forest=list(range(n))
            for h in range(1,n):
                i,j=sorted(rng.sample(range(len(forest)),2),reverse=True)
                a,b=forest.pop(i),forest.pop(j);forest.append((h,a,b))
            return forest[0]
        for _ in range(20):
            a,b=random_topology(),random_topology()
            t=retime(a,sorted(rng.sample(range(1,5*n),n-1)))
            r=retime(b,sorted(rng.sample(range(1,5*n),n-1)))
            d=dct_distance(t,r)
            z=solve(rank_slack(t),rank_slack(r),check=True)
            K=dct_distance(a,b)
            assert d==z.distance+K
            T=transform(t,lambda j,h:Fraction(h,7))
            R=transform(r,lambda j,h:Fraction(h,11))
            exact=solve(T,R,check=True).distance
            assert exact==solve(R,T,check=True).distance
            # Independently reconstruct whole clock vectors for the chord
            # certificate, checking the optimized changed-coordinate accumulator.
            cert=euclidean_certificate(T,R)
            state=TreeState(T);start=state.clocks();squares=[]
            for move in cert['moves']:
                if move.kind!='length':
                    end=state.clocks();squares.append(sum((a-b)**2 for a,b in zip(start,end)))
                    state.apply(move);start=state.clocks()
                else:state.apply(move)
            end=state.clocks();squares.append(sum((a-b)**2 for a,b in zip(start,end)))
            assert cert['squared_segments']==tuple(q for q in squares if q)
            assert cert['l1_distance']==exact
            for delta in [Fraction(1),Fraction(1,3),Fraction(1,10**30)]:
                qt,qr=round_grid(T,delta),round_grid(R,delta)
                # Convert exact integral Fraction nodes for independent DCT code.
                qt=transform(qt,lambda j,h:int(h));qr=transform(qr,lambda j,h:int(h))
                score=delta*(dct_distance(qt,qr)-K)
                rounded=solve(floor_times(T,delta),floor_times(R,delta),check=True).distance
                assert score==rounded
                assert abs(score-exact)<=(n-1)*delta
            cases+=1
    return cases


def check_ties_and_sharpness():
    # Different binary resolutions and rank refinements of exactly one point.
    zero_cases=0
    for n in range(2,6):
        trees=ranked_trees(n)
        root=retime(trees[0],[Fraction(3,2)]*(n-1))
        for top in trees:
            t=retime(top,[Fraction(3,2)]*(n-1))
            assert solve(root,t,check=True).distance==0
            zero_cases+=1
        t=retime(trees[0],list(range(2,2*n,2)))
        r=transform(t,lambda j,h:h+1)
        cert=euclidean_certificate(t,r)
        assert cert['l1_distance']==n-1
        assert cert['squared_segments']==(Fraction(n-1),)
        # One changed clock gives the other sharp endpoint, ratio one.
        s=transform(t,lambda j,h:h+Fraction(j==n-2))
        assert solve(t,s).distance==1
        # The sharp N*delta rounding coefficient is approached in one chamber.
        eps=Fraction(1,10**6)
        a=retime(trees[0],[2*j+1-eps for j in range(n-1)])
        b=retime(trees[0],[2*j+2+eps for j in range(n-1)])
        exact=solve(a,b).distance
        rounded=solve(floor_times(a,Fraction(1)),floor_times(b,Fraction(1))).distance
        assert rounded-exact==(n-1)*(1-2*eps)
    return zero_cases


if __name__=='__main__':
    report={'glued_grids':check_glued_grids(),
            'slack_and_three_rounding_scales':check_slack_and_rounding(),
            'zero_face_refinements':check_ties_and_sharpness()}
    Path(__file__).with_name('verification.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))
