#!/usr/bin/env python3
"""Exact data, certificate, reconstruction and negative-witness checks."""
from pathlib import Path
from itertools import combinations,product
from collections import Counter
import json,random,re
from trees import data
from solve import solve,distances,quartet_from_dist,small_rows,linear_holes
ROOT=Path(__file__).resolve().parents[1]

def check_cert(cert,rows):
    nodes=cert['nodes'];D=set(cert['domain']);Cs=[set(x) for x in cert['constraints']];counts=Counter()
    def visit(i,ctx):
        z=nodes[i];counts[z[0]]+=1
        if z[0]=='leaf':
            assert all(j in ctx and rows[z[1]][j]==ctx[j] for j in D);return
        if z[0]=='bad':
            assert not any(all(j not in ctx or row[j]==ctx[j] for j in Cs[z[1]]) for row in rows);return
        assert z[0]=='split' and z[1] in D
        for x,child in enumerate(z[2:]):
            dc=dict(ctx);dc[z[1]]=x;visit(child,dc)
    visit(cert['root'],{})
    assert counts==cert['counts']
    return counts

ss5,_,_,rr5=data(5); rr5=sorted(tuple(r[ss5.index(tuple(x for x in range(5) if x!=i))] for i in range(5)) for r in rr5)
ss6,bb6,_,rr6=data(6)
certs={}
for path in sorted((ROOT/'checks').glob('*.json')):
    if not path.stem.startswith(('Five','Six')):continue
    certs[path.stem]=dict(check_cert(json.loads(path.read_text()),rr5 if path.stem.startswith('Five') else rr6))
# Compare the literal Lean data, not just the generator's Python objects.
text=(ROOT/'lean/LinearQuartets/Defs.lean').read_text()
for name,expected in [('fiveRows',rr5),('sixRows',rr6)]:
    body=text.split('def '+name+' :',1)[1].split('\n\n',1)[0]
    if name == 'fiveRows':
        actual=[tuple(map(int,x.split(','))) for x in re.findall(r'!\[([0-2](?:,[0-2])+)\]',body)]
    else:
        word=int(re.search(r'0x([0-9a-f]+)',body)[1],16)
        actual=[tuple((word >> (2*(15*r+i))) & 3 for i in range(15)) for r in range(105)]
    assert actual==[tuple(x) for x in expected]
# Every possible one-hole five-table, including incompatible cases.
five_tests=0
for hole in range(5):
    D=[i for i in range(5) if i!=hole]
    for vals in product(range(3),repeat=4):
        obs={ss5[i]:v for i,v in zip(D,vals)}
        result=solve(5,obs)
        gold=[r for r in small_rows(5)[1] if all(r[i]==v for i,v in zip(D,vals))]
        assert result['compatible']==bool(gold)
        if gold:
            assert len(gold)==1
            dist=distances(result['edges'],range(5))
            assert all(quartet_from_dist(dist,S)==v for S,v in obs.items())
        five_tests+=1
# Every full six-tree with every one-hole support, and all single-entry corruptions.
six_valid=six_noisy=0
for r in rr6:
    for hole in range(15):
        obs={S:r[j] for j,S in enumerate(ss6) if j!=hole}
        ans=solve(6,obs)
        assert ans['compatible'] and ans['unique'];six_valid+=1
        D=distances(ans['edges'],range(6))
        assert all(quartet_from_dist(D,S)==v for S,v in obs.items())
        # Two deterministically selected corruptions per deletion.
        k=(hole+1)%15
        for delta in (1,2):
            noise=dict(obs);noise[ss6[k]]=(r[k]+delta)%3
            ans=solve(6,noise,reconstruct_tree=False)
            gold=any(all(v[j]==x for j,S in enumerate(ss6) if (x:=noise.get(S)) is not None) for v in rr6)
            assert ans['compatible']==gold
            if not gold:
                C=ans['conflict'];taxa=sorted(set().union(*(set(x['taxa']) for x in C)))
                assert len(C)<=3 and len(taxa)<=6
                ss,rows=small_rows(len(taxa));mapped=[tuple(taxa[i] for i in x) for x in ss]
                assert not any(all(row[mapped.index(tuple(q['taxa']))]==q['value'] for q in C) for row in rows)
            six_noisy+=1
# Exact sharpness witness in the paper.
val=[0,0,0,0,1,0,0,1,1,2,0,1,1,2,2];present=[i for i in range(15) if i not in (0,5)]
assert len(set(ss6[0])&set(ss6[5]))==2
assert all(any(all(r[i]==val[i] for i in I) for r in rr6) for I in combinations(present,3))
assert not any(all(r[i]==val[i] for i in present) for r in rr6)
assert max(sum(r[i]==val[i] for i in present) for r in rr6)==12
# Larger literal trees and a deterministic linear-hole design.
rng=random.Random(1729);large=0
for n in range(7,13):
    # Random literal trees constructed by sequential edge subdivision.
    for trial in range(10):
        edges={(0,n),(1,n),(2,n)};node=n+1
        for leaf in range(3,n):
            a,b=rng.choice(sorted(edges));edges.remove((a,b));edges.update({tuple(sorted((a,node))),tuple(sorted((b,node))),tuple(sorted((leaf,node)))});node+=1
        dist=distances(edges,range(n));obs={S:quartet_from_dist(dist,S) for S in combinations(range(n),4)}
        shuffled=list(obs);rng.shuffle(shuffled);holes=[]
        for H in shuffled:
            if all(len(set(H)&set(K))<=1 for K in holes):holes.append(H)
        for H in holes:del obs[H]
        assert linear_holes(holes)[0]
        ans=solve(n,obs)
        assert ans['compatible']
        D=distances(ans['edges'],range(n))
        assert all(quartet_from_dist(D,S)==quartet_from_dist(dist,S) for S in combinations(range(n),4));large+=1
report={'certificates':len(certs),'certificate_counts':certs,'five_exhaustive_partial_tables':five_tests,
        'six_tree_deletion_cases':six_valid,'six_noisy_cases':six_noisy,'sharp_witness_triples':286,
        'sharp_witness_max_score':'12/13','larger_tree_cases_n7_to_n12':large}
(ROOT/'checks/verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='certificate_counts'},indent=2))
