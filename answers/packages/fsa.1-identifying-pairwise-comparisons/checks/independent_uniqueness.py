from certify import certify
from functools import lru_cache
from itertools import combinations, product

def alignments(lengths):
    offsets=[]; total=0
    for n in lengths: offsets.append(total); total+=n
    @lru_cache(None)
    def rec(pos):
        if pos==lengths: return frozenset({()})
        active=[i for i,n in enumerate(lengths) if pos[i]<n]
        out=set()
        for mask in range(1,1<<len(active)):
            chosen=[active[k] for k in range(len(active)) if mask>>k&1]
            block=tuple(offsets[i]+pos[i] for i in chosen)
            nxt=list(pos)
            for i in chosen: nxt[i]+=1
            for tail in rec(tuple(nxt)):
                out.add(tuple(sorted((block,)+tail)))
        return frozenset(out)
    owner=[i for i,n in enumerate(lengths) for _ in range(n)]
    return rec(tuple(0 for _ in lengths)),offsets,owner

def observation(partition, queried, owner):
    return frozenset((a,b) for block in partition for a,b in combinations(block,2)
                     if tuple(sorted((owner[a],owner[b]))) in queried)

def criterion(matches, queried, lengths, offsets, owner):
    n=len(owner); parent=list(range(n))
    def root(i):
        while parent[i]!=i:
            parent[i]=parent[parent[i]]; i=parent[i]
        return i
    for a,b in matches: parent[root(b)]=root(a)
    comp={}
    for i in range(n):comp.setdefault(root(i),[]).append(i)
    blocks=list(comp.values()); idx={v:k for k,B in enumerate(blocks) for v in B}
    reach={(idx[o+j],idx[o+j+1]) for o,L in zip(offsets,lengths) for j in range(L-1)}
    for k in range(len(blocks)):
        reach|={(i,j) for i in range(len(blocks)) for j in range(len(blocks))
                if (i,k) in reach and (k,j) in reach}
    assert all(i!=j for i,j in reach)
    for i,j in combinations(range(len(blocks)),2):
        if (i,j) in reach or (j,i) in reach:continue
        if not any(tuple(sorted((owner[a],owner[b]))) in queried
                   for a in blocks[i] for b in blocks[j]):return False
    return True

count=0; partitions=0
for lengths in [(0,0,0),(1,1,1),(2,1,1),(2,2,1),(2,2,2),(3,2,1),(1,1,1,1),(2,1,1,1)]:
    parts,offsets,owner=alignments(lengths); partitions+=len(parts)
    pairs=list(combinations(range(len(lengths)),2))
    local=0
    for mask in range(1<<len(pairs)):
        queried={pairs[k] for k in range(len(pairs)) if mask>>k&1}
        groups={}
        for p in parts:groups.setdefault(observation(p,queried,owner),[]).append(p)
        for obs,alternatives in groups.items():
            assert criterion(obs,queried,lengths,offsets,owner)==(len(alternatives)==1),(lengths,queried,obs)
            def coord(i):
                return (owner[i], i - offsets[owner[i]])
            answer = certify(lengths, queried, [(coord(a), coord(b)) for a,b in obs])
            assert answer["identified"] == (len(alternatives) == 1)
            def partition(key):
                return tuple(sorted(tuple(sorted(offsets[a]+b for a,b in col))
                                    for col in answer[key]))
            assert partition("columns") in alternatives
            if not answer["identified"]:
                assert partition("alternative") in alternatives
                assert partition("alternative") != partition("columns")
            count+=1;local+=1
    print(lengths,'homology partitions',len(parts),'observation classes',local)
print('PASS',partitions,'partitions',count,'observation classes')
