"""Exhaustive comparison with independent edge-split restriction tests."""
from itertools import combinations
from random import Random
from supertree import (bounded_decomposition, compatible, parse, primal,
                       rep_quartets, restrict, topologies, bits, run)


def clade_tree(shape,mask):
    anchor=mask&-mask
    rest=mask^anchor
    clades={(mask^c if c&anchor else c) for c in shape}
    def emit(s):
        if s.bit_count()==1: return chr(96+s.bit_length())
        interior=[c for c in clades if c!=s and (c&s)==c]
        maximal=[c for c in interior if not any(c!=z and (c&z)==c for z in interior)]
        used=0
        for c in maximal: used|=c
        return [emit(c) for c in sorted(maximal+list(bits(s^used)))]
    return [emit(anchor)]+emit(rest)


def literal_splits(adj):
    leaves={u for u in adj if u>=0}
    allbits=sum(1<<u for u in leaves)
    def side(u,v):
        if v>=0: return 1<<v
        return sum(side(v,w) for w in adj[v]-{u})
    return frozenset(min(a,allbits^a) for u in adj if u<0 for v in adj[u]
                     if v<u for a in [side(u,v)])


def representatives(n):
    bag=(1<<n)-1
    binar=topologies(bag)
    partial=set()
    for t in binar:
        ts=tuple(t)
        for m in range(1<<len(ts)): partial.add(frozenset(c for i,c in enumerate(ts) if m>>i&1))
    ids={chr(97+i):i for i in range(n)}
    for t in partial:
        encoded=clade_tree(t,bag)
        adj=parse(encoded,ids)
        assert literal_splits(adj)==t
        rows=rep_quartets(adj)
        for y in binar:
            obs=all(any((c&q) in (s,q^s) for c in y) for q,s in rows)
            assert obs==(t<=y)
    print(f'{n} taxa: {len(partial)} partially resolved inputs vs {len(binar)} binary outputs')


def cases():
    rng=Random(2006);n=7;mask=(1<<n)-1
    binar=topologies(mask)
    choices=[sum(1<<x for x in s) for k in (4,5,6) for s in combinations(range(n),k)]
    counts=[0,0]
    for trial in range(180):
        target=rng.choice(binar)
        profile=[]; specifications=[]
        for _ in range(rng.randrange(2,8)):
            b=rng.choice(choices)
            full=restrict(target,b) if trial%2==0 else rng.choice(topologies(b))
            partial=frozenset(c for c in full if rng.randrange(4))
            profile.append(clade_tree(partial,b))
            specifications.append((b,partial))
        expect=any(all(shape<=restrict(t,b) for b,shape in specifications) for t in binar)
        assert compatible(profile)==expect
        if trial%3==0:
            verdict,tree=run(profile,witness=True)
            assert verdict==expect
            if expect:
                observed=literal_splits(parse(tree,{chr(97+i):i for i in range(n)}))
                assert all(t<=restrict(observed,b) for b,t in specifications)
        counts[int(expect)]+=1
    print(f'180 seven-taxon profiles: {counts[1]} compatible, {counts[0]} incompatible')


def decompositions():
    def check(g,d,W):
        assert d is not None
        bags=[];tree=[]
        def walk(node,parent):
            vs,children=node; i=len(bags);bags.append(vs);tree.append(set())
            if parent is not None: tree[i].add(parent);tree[parent].add(i)
            for c in children:walk(c,i)
        walk(d,None)
        assert max(map(len,bags))<=4*W+1
        for v in g:
            idx={i for i,b in enumerate(bags) if v in b}
            seen={next(iter(idx))}; todo=list(seen)
            while todo:
                for j in (tree[todo.pop()]&idx)-seen: seen.add(j);todo.append(j)
            assert seen==idx
            for u in g[v]: assert any(u in b and v in b for b in bags)
    for n in (8,12,18):
        path={i:({i-1,i+1}&set(range(n))) for i in range(n)}
        check(path,bounded_decomposition(path,2),2)
    g={i:set(range(8))-{i} for i in range(8)}
    assert bounded_decomposition(g,2) is None
    print('balanced-separator routine: three valid path decompositions and one rejection')


if __name__=='__main__':
    for n in (4,5,6): representatives(n)
    cases()
    decompositions()
