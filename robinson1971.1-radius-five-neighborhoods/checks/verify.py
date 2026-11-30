#!/usr/bin/env python3
"""Run independent exact checks. Does not invoke Lean or claim kernel verification."""
from pathlib import Path
from itertools import product
from collections import defaultdict
import json, subprocess, sys
from core_oracle import BASE, get_data, skeleton, full_adjacency
sys.path.insert(0, str(BASE/'src'))
import neighborhoods as nd

def brute_components(t, n):
    g=skeleton(t,n)
    edges=[(v,w) for v in g for w in g[v] if v<w]
    answer=nd.ZERO
    for mask in range(1<<len(edges)):
        if mask.bit_count()>5: continue
        chosen=defaultdict(list)
        for k,(v,w) in enumerate(edges):
            if mask>>k&1:
                chosen[v].append(w);chosen[w].append(v)
        unseen=set(chosen)
        poly=nd.ONE
        while unseen:
            stack=[unseen.pop()]; vertices=set(stack)
            while stack:
                v=stack.pop()
                for w in chosen[v]:
                    if w in unseen:
                        unseen.remove(w);vertices.add(w);stack.append(w)
            sg={v:chosen[v] for v in vertices}
            poly=nd.mul(poly,nd.LOCAL[nd.canonical_shape(sg)])
        answer=nd.add(answer,poly)
    return answer

def long_caterpillar(n):
    m=n-2
    g={f'i{i}':[] for i in range(m)}
    for i in range(m-1):
        g[f'i{i}'].append(f'i{i+1}');g[f'i{i+1}'].append(f'i{i}')
    k=0
    for i in range(m):
        v=f'i{i}'
        for _ in range(3-len(g[v])):
            leaf=f'l{k}';k+=1;g[leaf]=[v];g[v].append(leaf)
    assert k==n
    return g

def main():
    data=get_data()
    triple_count=0
    for aa,bb,xx in product(range(32),repeat=3):
        A={i for i in range(5) if aa>>i&1};B={i for i in range(5) if bb>>i&1};X={i for i in range(5) if xx>>i&1}
        assert len(A-X)+len(X-B)==len(A-B)+len((A&B)-X)+len(X-(A|B))
        triple_count+=1
    brute_count=0
    for n,d in data.items():
        for t in d['trees']:
            if n>=8 and brute_count%13: # all through seven, deterministic eighth-leaf sample
                brute_count+=1;continue
            assert brute_components(t,n)==nd.source_spheres(full_adjacency(t,n))
            brute_count+=1
    assert len(nd.PROFILES)==19
    for n in range(3,26):
        p=nd.ordered_pair_spheres(n)
        assert p[0]==nd.binary_count(n)
        assert p[1]==nd.binary_count(n)*2*(n-3)
        assert all(x>=0 for x in p)
        assert sum(p)<=nd.binary_count(n)**2
        if n<=6: assert sum(p)==nd.binary_count(n)**2
        assert all(nd.chance(n,r)<=nd.chance(n,r+1) for r in range(5))
    n=10000
    big=nd.source_spheres(long_caterpillar(n))
    assert big[0]==1 and big[1]==2*(n-3)
    assert all(x>=0 for x in big)
    for bad in [{}, {'x':['x']}, {1:[], '1':[]}]:
        try: nd.source_spheres(bad)
        except ValueError: pass
        else: raise AssertionError('invalid input accepted')
    fixture=BASE/'examples'/'caterpillar8.json'
    fixture.write_text(json.dumps(long_caterpillar(8),indent=2)+'\n')
    run=subprocess.run([sys.executable,str(BASE/'src'/'neighborhoods.py'),'--tree',str(fixture),'--radius','6'],capture_output=True)
    assert run.returncode!=0 and b'0 through 5' in run.stderr
    out={'status':'passed','lean_compilation':'not run','core_vertices':sum(len(d['trees']) for d in data.values()),
         'directed_core_edges':sum(sum(map(len,d['neighbors'])) for d in data.values()),
         'representative_core_certificates':sum(len(d['cases']) for d in data.values()),
         'finite_set_identity_triples':triple_count,'degree_profiles':len(nd.PROFILES),
         'brute_component_checked_sources':sum(len(d['trees']) for n,d in data.items() if n<=7)+sum(1 for i in range(11464-len(data[8]['trees']),11464) if i%13==0),
         'source_count_large_taxa':n,'large_source_spheres':big,'probability_checks_taxa':[3,25],
         'invalid_input_and_radius_rejection':True}
    (BASE/'checks'/'verification-results.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out,indent=2))

if __name__=='__main__':main()
