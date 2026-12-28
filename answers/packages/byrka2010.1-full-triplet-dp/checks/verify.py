#!/usr/bin/env python3
"""Independent exact checks; does not invoke Lean or claim kernel verification."""
import json
from pathlib import Path
from itertools import combinations, product, permutations, combinations_with_replacement
from math import comb
from triplet_dp import *

ROOT=Path(__file__).resolve().parents[1]

def compositions(n):
    if n==0:
        yield ();return
    for a in range(1,n+1):
        for rest in compositions(n-a):yield (a,)+rest


def independent_core_enumeration():
    found=set()
    for sinks in (1,2):
        kinds=['T']*sinks+['R']*(2-sinks)+['S']*sinks
        for tail in set(permutations(kinds)):
            types=('O',)+tail;n=len(types)
            incoming=[0]+[1 if t=='T' else 2 for t in tail]
            outgoing=[2 if t in ('O','T') else 1 if t=='R' else 0 for t in types]
            def connected(edges,removed):
                vertices=set(range(n))-{removed};seen=set();todo=[min(vertices)]
                while todo:
                    u=todo.pop()
                    if u in seen:continue
                    seen.add(u)
                    for a,b in edges:
                        if removed in (a,b):continue
                        if a==u:todo.append(b)
                        if b==u:todo.append(a)
                return seen==vertices
            def accept(edges):
                if not all(connected(edges,v) for v in range(n)):return
                keys=[]
                for ren_tail in permutations(range(1,n)):
                    ren=(0,)+ren_tail
                    newtypes=['']*n
                    for old,new in enumerate(ren):newtypes[new]=types[old]
                    keys.append((tuple(newtypes),tuple(sorted((ren[a],ren[b])for a,b in edges))))
                found.add(min(keys))
            def rec(v,remaining,edges):
                if v==n:
                    if not any(remaining):accept(edges)
                    return
                if remaining[v]:return
                for targets in combinations_with_replacement(range(v+1,n),outgoing[v]):
                    rem=remaining.copy()
                    for w in targets:rem[w]-=1
                    if min(rem)>=0:rec(v+1,rem,edges+[(v,w)for w in targets])
            rec(0,incoming,[])
    assert len(found)==4
    return len(found)


def run():
    counts={};counts['independently_enumerated_level2_generators']=independent_core_enumeration()
    tables=[coefficient_table(i)for i in range(len(CORES))]
    artifact=json.loads((ROOT/'checks/coefficients.json').read_text())
    assert json.loads(json.dumps(tables))==artifact['coefficients']
    position_checks=0
    for gi,t in enumerate(tables):
        graph,groups=probe(gi);validate_graph(graph)
        triplets=displayed_triplets(graph)
        def count(a,b,c):return sum((min(x,y),max(x,y),z) in triplets for x,y,z in ((a,b,c),(a,c,b),(b,c,a)))
        for i in range(len(groups)):
            if i<t['edge_sides']:
                assert count(*groups[i])==1;position_checks+=1
            for j in range(len(groups)):
                if i==j:continue
                for a,b in combinations(groups[i],2):
                    for c in groups[j]:
                        expected=1+t['two'][i][j]
                        assert count(a,b,c)==expected
                        position_checks+=1
        for i,j,k,q in t['three']:
            for a,b,c in product(groups[i],groups[j],groups[k]):
                assert count(a,b,c)==q+1;position_checks+=1
    counts['probe_position_multiplicity_checks']=position_checks
    result=optimize(20)
    counts['compressed_size_vectors_through_20']=result['vectors']
    literal=[]
    for n in range(1,21):
        graph=build(result['reconstruct'](n));shape=validate_graph(graph)
        actual=len(displayed_triplets(graph))
        assert actual==result['counts'][n]
        literal.append({'n':n,'triplets':actual,**shape})
    counts['literal_attaining_networks_checked']=len(literal)
    # Exhaustive, uncompressed attachment-chain search. Every candidate is
    # converted to an actual graph and scored by its switchings.
    direct_candidates=0
    for n in range(2,6):
        maximum=0
        for a in range(1,n):
            p={'kind':'tree','children':[result['reconstruct'](a),result['reconstruct'](n-a)]}
            maximum=max(maximum,len(displayed_triplets(build(p))));direct_candidates+=1
        for gi,t in enumerate(tables):
            m,s=t['edge_sides'],t['sink_sides'];d=m+s
            for base in weak_compositions(n-s,d):
                sizes=base[:m]+tuple(a+1 for a in base[m:])
                if max(sizes)>=n:continue
                if any(sizes[i]+sizes[j]==0 for i,j in t['parallel']):continue
                for chains in product(*(tuple(compositions(a))for a in sizes[:m])):
                    p={'kind':'blob','core':gi,
                       'sides':[[result['reconstruct'](a)for a in chain]for chain in chains],
                       'sinks':[result['reconstruct'](a)for a in sizes[m:]]}
                    graph=build(p);validate_graph(graph)
                    maximum=max(maximum,len(displayed_triplets(graph)));direct_candidates+=1
        assert maximum==result['counts'][n]
    counts['uncompressed_literal_candidates_through_5']=direct_candidates
    # An independently coded published exact level-1 recurrence is a useful
    # nontrivial regression for the general side-chain compression.
    level1=optimize(20,1)['counts'];known=[0]*21
    for n in range(3,21):
        known[n]=max(comb(a,3)+2*comb(a,2)*(n-a)+a*comb(n-a,2)+known[n-a]
                     for a in range(1,n+1))
    assert level1==known
    counts['published_level1_optimum_comparisons']=20
    side_checks=0
    for n in range(9):
        for b in range(13):
            brute=max(sum(result['excess'][a]for a in xs)+b*sum(a*c for a,c in combinations(xs,2))
                      for xs in compositions(n))
            assert brute==result['side'][n][b];side_checks+=1
    counts['exhaustive_side_dp_comparisons']=side_checks
    report={'status':'PASS','checks':counts,'literal_networks':literal,
            'full_triplet_optima_through_20':result['counts'][1:],
            'scope':'Exact integer reference implementation and literal graph checks; standard generator decomposition is cited separately.',
            'lean_compilation':'NOT RUN','comparator':'NOT RUN','nanoda':'NOT RUN'}
    (ROOT/'checks/verification.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))

if __name__=='__main__':run()
