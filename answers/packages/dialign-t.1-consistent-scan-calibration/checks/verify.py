#!/usr/bin/env python3
"""Independent finite checks against literal fragment placements and full sequences."""
from fractions import Fraction as Q
from itertools import product, combinations
from collections import defaultdict
from math import comb
from reference import (Shape,Fragment,distribution,brute_distribution,full_samples,
                       exact_tail,adjusted_bound)


def fixed_shapes():
    # Two one-letter blocks: the block order is a real consistency constraint.
    yield Shape((2,2),((1,1),(1,1)),(
        Fragment((0,0,0),(1,0,0),1),Fragment((0,1,0),(1,1,0),1)))
    # Nontrivial shared letters, distinct overlapping fragments and negative scores.
    yield Shape((4,4,4),((3,),(3,),(3,)),(
        Fragment((0,0,0),(1,0,0),3),Fragment((1,0,0),(2,0,0),3),
        Fragment((0,0,1),(2,0,1),2)))
    # Labeled blocks separated by arbitrary nonnegative gaps.
    yield Shape((4,5,4),((2,1),(2,1),(2,1)),(
        Fragment((0,0,0),(1,0,0),2),Fragment((1,0,0),(2,0,0),2),
        Fragment((0,1,0),(2,1,0),1),Fragment((1,1,0),(2,1,0),1)))


def check_geometry(shape):
    seen=set();n=0
    for p in shape.placements():
        enc=tuple(p[v] for v in shape.sites)
        assert enc not in seen;seen.add(enc);n+=1
        assert len(set(p.values()))==len(p)
        for r,bs in enumerate(shape.blocks):
            row=[v for v in shape.sites if v[0]==r]
            pos=[p[v][1] for v in row]
            assert pos==sorted(set(pos))
            assert all(0<=t<shape.lengths[r] for t in pos)
        for f in shape.fragments:
            l=[p[u][1] for u,v in f.pairs()]
            r=[p[v][1] for u,v in f.pairs()]
            assert all(b==a+1 for a,b in zip(l,l[1:]))
            assert all(b==a+1 for a,b in zip(r,r[1:]))
    assert n==shape.placement_count
    return n


def check_graphs():
    checks=0
    for n in range(2,5):
        edges=list(combinations(range(n),2))
        for flags in product((0,1),repeat=len(edges)):
            chosen=[e for e,z in zip(edges,flags) if z]
            active={v for e in chosen for v in e}
            if not chosen: continue
            # Isolated physical rows have no fragment sites and integrate to one.
            shape=Shape((1,)*n,tuple((1,) if i in active else () for i in range(n)),
                        [Fragment((u,0,0),(v,0,0),1) for u,v in chosen])
            background=((Q(1,2),Q(1,2)),)*n
            matrix=((1,0),(0,1))
            p,w=distribution(shape,background,matrix)
            assert p==brute_distribution(shape,background,matrix)
            # Exact source-realized tail-to-Potts reduction, including isolated rows.
            Z=sum(2**sum(a[u]==a[v] for u,v in chosen)
                  for a in product(range(2),repeat=n))
            recovered=2**n*(1+sum(Q(2**(t-1))*exact_tail(p,t)
                                   for t in range(1,len(chosen)+1)))
            assert Z==recovered
            checks+=1
    return checks


def check_scan_calibration():
    # Actual full-sequence scan, with overlapping placements and nonuniform laws.
    shapes=[Shape((3,3,3),((2,),(2,),(2,)),[
        Fragment((u,0,0),(v,0,0),2) for u,v in es])
        for es in (((0,1),(1,2)),((0,1),(0,2),(1,2)))]
    background=((Q(1,2),Q(1,2)),(Q(1,3),Q(2,3)),(Q(3,4),Q(1,4)))
    matrix=((1,0),(0,1));prior=Q(1,2)
    dists=[distribution(s,background,matrix)[0] for s in shapes]
    placements=[tuple(s.placements()) for s in shapes]
    expected=[defaultdict(Q),defaultdict(Q)];scan=[defaultdict(Q),defaultdict(Q)]
    adjusted=defaultdict(Q);samples=0
    for seq,mass in full_samples(shapes[0].lengths,background):
        minimum=Q(1)
        for i,shape in enumerate(shapes):
            vals=[shape.placement_score(seq,p,matrix) for p in placements[i]]
            best=max(vals)
            minimum=min(minimum,adjusted_bound(shape,dists[i],best,prior))
            for t in range(len(shape.edges)+1):
                expected[i][t]+=mass*sum(v>=t for v in vals)
                scan[i][t]+=mass*(best>=t)
        adjusted[minimum]+=mass;samples+=1
    for i,shape in enumerate(shapes):
        for t in expected[i]:
            lam=shape.placement_count*exact_tail(dists[i],t)
            assert expected[i][t]==lam
            assert scan[i][t]<=min(Q(1),lam)
    for alpha in sorted(adjusted):
        rejected=sum(p for a,p in adjusted.items() if a<=alpha)
        assert rejected<=alpha,(alpha,rejected)
    return samples,len(adjusted),scan[0][4],expected[0][4]


def examples():
    matrix=tuple(tuple(int(i==j) for j in range(4)) for i in range(4))
    bg=((Q(1,4),)*4,)*3
    triangle=Shape((1,1,1),((1,),(1,),(1,)),[
        Fragment((u,0,0),(v,0,0),1) for u,v in combinations(range(3),2)])
    p,_=distribution(triangle,bg,matrix)
    assert exact_tail(p,3)==Q(1,16)
    assert Q(1,4)**3==Q(1,64)
    chain=next(fixed_shapes());p,_=distribution(chain,bg[:2],matrix)
    assert exact_tail(p,2)==Q(1,16)
    pair_scan=sum(m for seq,m in full_samples((2,2),bg[:2])
                  if any(a==b for a in seq[0] for b in seq[1]))
    assert pair_scan==Q(43,64)
    assert pair_scan**2==Q(1849,4096)
    return {'triangle_exact':'1/16','triangle_fragment_product':'1/64',
            'ordered_chain_exact':'1/16','ordered_chain_fragment_product':str(pair_scan**2)}


if __name__=='__main__':
    geometry=0;distributions=0;width=0
    for shape in fixed_shapes():
        geometry+=check_geometry(shape)
        for q,matrix in [(2,((2,-1),(-2,3))),(3,((2,-1,0),(-2,3,1),(1,-1,2)))]:
            background=tuple(tuple(Q(a+1+(r%2),sum(j+1+(r%2) for j in range(q)))
                                   for a in range(q)) for r in range(len(shape.blocks)))
            d,w=distribution(shape,background,matrix)
            assert d==brute_distribution(shape,background,matrix)
            distributions+=1;width=max(width,w)
    graphs=check_graphs()
    samples,thresholds,scan,expected=check_scan_calibration()
    print({'literal_placements_checked':geometry,'nonuniform_negative_score_distributions':distributions,
           'source_graph_tail_reductions':graphs,'full_sequence_samples':samples,
           'adaptive_rejection_thresholds':thresholds,'example_scan':str(scan),
           'example_first_moment':str(expected),'max_elimination_width':width,
           'bias_examples':examples()})
