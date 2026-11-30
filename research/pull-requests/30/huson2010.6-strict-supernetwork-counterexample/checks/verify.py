#!/usr/bin/env python3
"""Independent exact checks from literal tree graphs and integer taxon masks."""
from itertools import combinations, product
import json

SPECS = [("ad", "bc"), ("ac", "bd"), ("ab", "ce"), ("ab", "de")]
SCHEDULE = [(12,6),(10,7),(0,6),(1,6),(2,7),(3,7),(4,6),(5,6),
            (6,8),(6,11),(6,13),(6,15),(7,9),(7,14)]

def mask(chars): return sum(1 << (ord(c) - ord('a')) for c in chars)
def canon(a,b):
    # Alphabetical-side order, matching the human witness table.
    key=lambda v: tuple(i for i in range(v.bit_length()) if v >> i & 1)
    return (a,b) if key(a)<key(b) else (b,a)
def name(p): return '|'.join(''.join(chr(97+i) for i in range(5) if x>>i&1) for x in p)
def compat(p,q): return any(not(a&b) for a in p for b in q)
def moves(p,q):
    for a,b in (p,p[::-1]):
        for c,d in (q,q[::-1]):
            if a&c and b&c and b&d and not a&d:
                r,s=canon(a,b|d),canon(a|c,d)
                if (r,s)!=(p,q): yield r,s

def graph_quartet(left,right,blocks):
    """Quartet graph, replacing each original leaf by a star on its block."""
    adj={};labels={}
    def edge(a,b):adj.setdefault(a,set()).add(b);adj.setdefault(b,set()).add(a)
    edge('u','v')
    for side,centre in [(left,'u'),(right,'v')]:
        for c in side:
            block=blocks[c]
            if len(block)==1:
                z=('leaf',block[0]);edge(centre,z);labels[z]=block[0]
            else:
                z=('star',c);edge(centre,z)
                for x in block:
                    leaf=('leaf',x);edge(z,leaf);labels[leaf]=x
    # Check a literal connected acyclic graph with distinct leaf labels.
    seen=set();stack=['u']
    while stack:
        v=stack.pop()
        if v in seen:continue
        seen.add(v);stack.extend(adj[v]-seen)
    assert len(seen)==len(adj)
    assert sum(map(len,adj.values()))//2==len(adj)-1
    assert len(labels)==len(set(labels.values()))
    assert {v for v in adj if len(adj[v])==1}==set(labels)
    taxa=sum(1<<x for x in labels.values());splits=set()
    for a in adj:
        for b in adj[a]:
            side=set();stack=[a]
            while stack:
                x=stack.pop()
                if x in side:continue
                side.add(x)
                stack.extend(y for y in adj[x] if not(x==a and y==b) and y not in side)
            A=sum(1<<labels[x] for x in side if x in labels)
            assert A and taxa^A
            splits.add(canon(A,taxa^A))
    assert all(compat(p,q) for p,q in combinations(splits,2))
    return taxa,splits

def supported(p,T):
    U,splits=T;a,b=p[0]&U,p[1]&U
    return not(a and b) or canon(a,b) in splits

def main():
    blocks={c:[ord(c)-97] for c in 'abcde'}
    trees=[graph_quartet(a,b,blocks) for a,b in SPECS]
    state=sorted(set().union(*(s for u,s in trees)),key=name)
    assert len(state)==16
    p=canon(mask('abd'),mask('ce'));q=canon(mask('abc'),mask('de'))
    trace=[]
    for k,(i,j) in enumerate(SCHEDULE):
        options=list(moves(state[i],state[j]));assert options
        if k==0:options=[v for v in options if p in v]
        if k==1:options=[v for v in options if q in v]
        r,s=options[0];trace.append([i,j,name(state[i]),name(state[j]),name(r),name(s)])
        state[i],state[j]=r,s
    assert all(a|b==31 for a,b in state)
    assert not any(list(moves(a,b)) for a,b in combinations(state,2))
    strict={s for s in state if all(supported(s,T) for T in trees)}
    strict|={canon(1<<i,31^(1<<i)) for i in range(5)}
    expected={canon(1<<i,31^(1<<i)) for i in range(5)}|{p,q}
    assert strict==expected and not compat(p,q)
    # Every pattern of nonempty block sizes 1,2,3: actual graphs, not only lifted sets.
    inflations=0
    for sizes in product(range(1,4),repeat=5):
        blocks={};n=0
        for c,k in zip('abcde',sizes):blocks[c]=list(range(n,n+k));n+=k
        def lift(chars):return sum(1<<x for c in chars for x in blocks[c])
        bp=canon(lift('abd'),lift('ce'));bq=canon(lift('abc'),lift('de'))
        tt=[graph_quartet(a,b,blocks) for a,b in SPECS]
        assert all(supported(s,T) for s in (bp,bq) for T in tt)
        assert not compat(bp,bq)
        assert any(bp in z for z in moves(canon(lift('ad'),lift('bc')),canon(lift('ab'),lift('ce'))))
        assert any(bq in z for z in moves(canon(lift('ac'),lift('bd')),canon(lift('ab'),lift('de'))))
        inflations+=1
    result={'input_graphs':4,'initial_splits':16,'productive_moves':14,
      'terminal_full_slots':len(state),'strict_output':sorted(map(name,strict)),
      'incompatible_pair':[name(p),name(q)],'literal_block_graph_profiles':inflations,
      'lean_compilation':'not run; source-reviewed draft only'}
    print(json.dumps(result,indent=2))
    return result,trace

if __name__=='__main__':main()
