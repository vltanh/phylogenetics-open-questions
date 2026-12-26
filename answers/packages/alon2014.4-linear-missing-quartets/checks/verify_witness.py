#!/usr/bin/env python3
"""Exact checks for the new support-witness extension; no Lean invocation."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import json,random,re
from trees import data
from solve import solve,free_witnesses,small_rows,distances,quartet_from_dist,local_profile
ROOT=Path(__file__).resolve().parents[1]
S,B,T,V=data(6)

def check_certificate(cert):
    nodes=cert['nodes'];D=cert['domain'];C=cert['constraints'];counts=Counter()
    def go(i,p):
        node=nodes[i];counts[node[0]]+=1
        if node[0]=='leaf':
            assert all(j in p and V[node[1]][j]==p[j] for j in D);return
        if node[0]=='bad':
            assert not any(all(j not in p or r[j]==p[j] for j in C[node[1]]) for r in V);return
        assert node[0]=='split' and node[1] in D
        for v,child in enumerate(node[2:]):go(child,{**p,node[1]:v})
    go(cert['root'],{})
    assert dict(counts)==cert['counts']
    return dict(counts)

certs={}
for a in range(6):
    path=ROOT/'checks'/f'SixAnchor{a}.json'
    certs[path.stem]=check_certificate(json.loads(path.read_text()))
# Parse the literal finite forcing witnesses, including their order.
text=(ROOT/'lean/LinearQuartets/AnchorForcing.lean').read_text()
body=text.split('def anchorPairBits :',1)[1].split('\n\n',1)[0]
words=[int(h,16) for h in re.findall(r'0x([0-9a-f]+)',body)]
assert len(words)==6
pairs=[((word >> (8*i)) & 15, (word >> (8*i+4)) & 15)
       for word in words for i in range(105*15)]
assert len(pairs)==6*105*15
forcing=0
for a in range(6):
    for ri,r in enumerate(V):
        for i,ss in enumerate(S):
            j,k=pairs[(a*105+ri)*15+i]
            if a in ss:continue
            assert a in S[j] and a in S[k]
            assert not (B[3*j+r[j]]&B[3*k+r[k]]&~B[3*i+r[i]])
            forcing+=1

def check_answer(n,obs,ans,gold):
    assert ans['in_class'] and ans['compatible']==gold
    if not gold:
        C=ans['conflict'];taxa=sorted(set().union(*(set(q['taxa']) for q in C)))
        assert 1<=len(C)<=3 and len(taxa)<=6
        supports,rows=small_rows(len(taxa));mapped=[tuple(taxa[i] for i in q) for q in supports]
        assert all(tuple(q['taxa']) in obs and obs[tuple(q['taxa'])]==q['value'] for q in C)
        assert not any(all(r[mapped.index(tuple(q['taxa']))]==q['value'] for q in C) for r in rows)

valid=noisy=0
for a in range(6):
    keep=[i for i,s in enumerate(S) if a in s]
    for r in V:
        obs={S[i]:r[i] for i in keep}
        check_answer(6,obs,solve(6,obs,False),True);valid+=1
        for delta in (1,2):
            q=dict(obs);i=keep[(valid+delta)%len(keep)];q[S[i]]=(r[i]+delta)%3
            gold=any(all(v[S.index(s)]==x for s,x in q.items()) for v in V)
            check_answer(6,q,solve(6,q,False),gold);noisy+=1
# A nonlinear pattern covering every taxon, so no global anchor exists.
example=[(0,1,2,3),(0,1,2,4),(5,6,7,8),(5,6,7,9)]
w,bad=free_witnesses(10,example)
assert w is not None and set().union(*map(set,example))==set(range(10))
assert len(set(example[0])&set(example[1]))==3
# Arbitrary support patterns in the new class, including dense anchor patterns,
# separated clusters and patterns whose witnesses differ across holes.
rng=random.Random(94017);large=0;negative=0
for n in range(7,13):
    for trial in range(12):
        edges={(0,n),(1,n),(2,n)};node=n+1
        for leaf in range(3,n):
            a,b=rng.choice(sorted(edges));edges.remove((a,b));edges.update({tuple(sorted((a,node))),tuple(sorted((b,node))),tuple(sorted((leaf,node)))});node+=1
        D=distances(edges,range(n));full={q:quartet_from_dist(D,q) for q in combinations(range(n),4)}
        if trial<4:
            anchor=trial%n;holes=[q for q in full if anchor not in q and rng.random()<.85]
        elif trial<8:
            groups=[set(range(n//2)),set(range(n//2,n))]
            holes=[q for q in full if any(set(q)<=g for g in groups)]
        else:
            candidates=list(full);rng.shuffle(candidates);holes=[]
            for q in candidates:
                if free_witnesses(n,holes+[q])[0] is not None:holes.append(q)
        assert free_witnesses(n,holes)[0] is not None
        obs={q:v for q,v in full.items() if q not in set(holes)}
        ans=solve(n,obs)
        assert ans['in_class'] and ans['compatible'] and ans['unique']
        D2=distances(ans['edges'],range(n))
        assert all(quartet_from_dist(D2,q)==v for q,v in full.items());large+=1
        if n==7:
            _,_,_,rows7=data(7);S7=list(combinations(range(7),4))
            q=dict(obs);pick=rng.choice(list(q));q[pick]=(q[pick]+1)%3
            gold=any(all(row[S7.index(s)]==v for s,v in q.items()) for row in rows7)
            check_answer(n,q,solve(n,q,False),gold);negative+=not gold
# Exercise the second rejection stage: the first anchored six-set is
# compatible, but another hole's free chart forces a different value.
bridge=json.loads((ROOT/'checks/bridge_case.json').read_text())
obs={tuple(q['taxa']):q['value'] for q in bridge['quartets']}
holes=[q for q in combinations(range(8),4) if q not in obs]
w,_=free_witnesses(8,holes)
assert w=={(0,1,2,3):7,(0,1,2,4):6,(0,3,5,6):4,(1,4,5,7):3}
filled=dict(obs)
for H,x in w.items():
    mapped,rows=local_profile(obs,tuple(sorted((*H,x))))
    assert len(rows)==1
    filled[H]=rows[0][mapped.index(H)]
assert not local_profile(filled,(0,1,2,3,4))[1]
assert local_profile(obs,(0,1,2,3,4,7))[1]
check_answer(8,obs,solve(8,obs,False),False)
report={'new_anchor_certificates':certs,'literal_pair_forcing_cases':forcing,
        'six_full_anchor_tree_cases':valid,'six_corrupted_anchor_cases':noisy,
        'larger_reconstruction_cases_n7_to_n12':large,'n7_corruptions_with_verified_rejection':negative,
        'nonlinear_no_global_anchor_example':example,'two_stage_bridge_case_verified':True}
(ROOT/'checks/witness_verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
