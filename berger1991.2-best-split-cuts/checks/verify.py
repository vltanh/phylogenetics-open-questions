#!/usr/bin/env python3
"""Independent finite exact checks of literal costs, reductions and easy classes."""
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import json
from solve import (Instance, PATHS, GUARD_PATHS, lift_graph, guarded_literal, guarded_exhaustive,
                   unweighted_guarded_literal,unweighted_guarded_exhaustive)


def all_graphs(n):
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        yield [p for i, p in enumerate(pairs) if mask >> i & 1]


def cut(edges, side):
    return sum(side[a] != side[b] for a, b in edges)


def maxcut(n, edges):
    return max(cut(edges, (False,)+s) for s in product((False, True), repeat=n-1))


def main():
    counts = {'literal_split_checks':0, 'subdivision_cuts':0, 'graphs':0,
              'binary_instances':0, 'metric_graphs':0, 'triangle_checks':0,
              'count_vector_instances':0, 'guard_pair_checks':0,
              'guard_reduction_graphs':0, 'guard_full_searches':0,
              'unweighted_guard_graphs':0,'unweighted_guard_paths':0}
    # Independently enumerate allowed two-column paths from the consumption rule.
    def paths(i,j,last=''):
        if i==j==0: return ['']
        out=[]
        if i and last!='V': out+=['H'+p for p in paths(i-1,j,'H')]
        if j and last!='H': out+=['V'+p for p in paths(i,j-1,'V')]
        if i and j: out+=['D'+p for p in paths(i-1,j-1,'D')]
        return out
    assert set(paths(2,2)) == set(GUARD_PATHS)
    dist=lambda a,b:0 if a==b else (3 if 3 in (a,b) else 6)
    for a,b,c in product(range(4),repeat=3):
        assert dist(a,c)<=dist(a,b)+dist(b,c)
    for a,b,sa,sb,p in product(range(3),range(3),(False,True),(False,True),GUARD_PATHS):
        inst=Instance([a,b],range(3),[[0,3,3],[3,0,3],[3,3,0]],1)
        expected=dist(a,b) if p=='DD' or sa==sb else 5
        assert guarded_literal(inst,(sa,sb),p)==expected
        counts['guard_pair_checks']+=1
    # Direct column scoring for arbitrary rational scoring data and both gap orders.
    for n in range(2, 6):
        for r in range(8):
            labels = tuple((i+r)%3 for i in range(n))
            matrix = [[Q((a-b)**2+r-2, 3) for b in range(3)] for a in range(3)]
            weights = [Q((i+j+r)%4, 2) for i,j in combinations(range(n),2)]
            inst = Instance(labels, range(3), matrix, Q(r+1,4), weights)
            for side in inst.splits():
                vals = [inst.literal(side,p) for p in PATHS]
                assert vals[0] == inst.baseline()
                assert vals[1] == vals[2] == inst.baseline()-inst.gain(side)
                assert min(vals) == inst.baseline()-max(0,inst.gain(side))
                counts['literal_split_checks'] += 1
    # Every simple graph through four vertices, all cuts of the lifted graph.
    for n in range(2,5):
        for edges in all_graphs(n):
            if not edges:
                continue
            inst, h = lift_graph(n, edges)
            m = len(edges)
            best_h = 0
            for tail in product((False,True), repeat=inst.n-1):
                side = (False,)+tail
                hv = cut(h, side)
                assert hv <= 2*m+cut(edges,side[:n])
                best_h = max(best_h,hv)
                counts['subdivision_cuts'] += 1
            mc = maxcut(n,edges)
            assert best_h == 2*m+mc
            assert inst.baseline() == 9*m
            # Each original cut has the explicit proper attaining extension.
            for side in product((False,True), repeat=n):
                ext = side+tuple(b for u,v in edges for b in (not side[u],not side[v]))
                assert len(set(ext)) == 2
                assert cut(h,ext) == 2*m+cut(edges,side)
                assert inst.literal(ext,'HV') == 7*m-cut(edges,side)
                assert guarded_literal(inst,ext,'DD') == 18*m
                assert guarded_literal(inst,ext,'HDV') == 16*m-cut(edges,side)
                assert guarded_literal(inst,ext,'VDH') == 16*m-cut(edges,side)
            counts['graphs'] += 1
            counts['guard_reduction_graphs'] += 1
            if n <= 3:
                value,_=guarded_exhaustive(inst)
                assert value==16*m-mc
                counts['guard_full_searches'] += 1
    # Binary weighted instances, including zero weights and all one-letter inputs.
    for n in range(2,5):
        for labels in product('AB',repeat=n):
            for edges in all_graphs(n):
                eset=set(edges)
                ws=[int((i,j) in eset) for i,j in combinations(range(n),2)]
                inst=Instance(labels,'AB',[[0,3],[3,0]],1,ws)
                fast,side,paths=inst.binary_fixed_cost()
                brute,_=inst.exhaustive()
                assert fast == brute
                for x in inst.splits():
                    label_side=tuple(a=='B' for a in labels)
                    assert inst.gain(x) <= inst.gain(label_side)
                counts['binary_instances'] += 1
    # Unweighted variable-alphabet metric construction for every graph through5.
    for n in range(2,6):
        for edges in all_graphs(n):
            eset={frozenset(e) for e in edges}
            matrix=[[0 if i==j else 2+int(frozenset((i,j)) in eset)
                     for j in range(n)] for i in range(n)]
            for a,b,c in product(range(n),repeat=3):
                assert matrix[a][c] <= matrix[a][b]+matrix[b][c]
                counts['triangle_checks'] += 1
            inst=Instance(range(n),range(n),matrix,1)
            for side in inst.splits():
                assert inst.gain(side) == cut(edges,side)
            counts['metric_graphs'] += 1
    # The full metric triangle through a gap prevents one-column improvement.
    for n in range(2,7):
        labels=tuple(i%3 for i in range(n))
        inst=Instance(labels,range(3),[[0 if i==j else 2 for j in range(3)] for i in range(3)],1)
        for side in inst.splits():
            assert min(inst.literal(side,p) for p in PATHS) == inst.baseline()
    # Compare the unweighted count-vector implementation with literal search.
    for n in range(2,7):
        for labels in product(range(3),repeat=n):
            matrix=[[Q((a-b)**2-1,2) for b in range(3)] for a in range(3)]
            inst=Instance(labels,range(3),matrix,Q(1,3))
            fast,_,_,_=inst.count_vectors()
            brute,_=inst.exhaustive()
            assert fast == brute
            counts['count_vector_instances'] += 1
    # Unweighted guarded construction: all graph/cut/path combinations through4.
    for n in range(2,5):
        for edges in all_graphs(n):
            eset={frozenset(e) for e in edges}
            matrix=[[0 if i==j else 5+int(frozenset((i,j)) in eset)
                     for j in range(n)] for i in range(n)]
            metric=[r+[3] for r in matrix]+[[3]*n+[0]]
            assert all(metric[a][c]<=metric[a][b]+metric[b][c]
                       for a,b,c in product(range(n+1),repeat=3))
            inst=Instance(range(n),range(n),matrix,1)
            for side in inst.splits():
                for path in GUARD_PATHS:
                    val=unweighted_guarded_literal(inst,side,path)
                    expected=inst.baseline()-(0 if path=='DD' else cut(edges,side))
                    assert val==expected
                    counts['unweighted_guard_paths'] += 1
            value,_=unweighted_guarded_exhaustive(inst)
            assert value==inst.baseline()-maxcut(n,edges)
            counts['unweighted_guard_graphs'] += 1
    report={'status':'PASS','arithmetic':'exact integers and fractions.Fraction',
            **counts,'lean_compiled':False,
            'scope':'Finite tests check the prototype; uniform claims use the paper and proof drafts.'}
    Path(__file__).with_name('verification.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))


if __name__=='__main__':
    main()
