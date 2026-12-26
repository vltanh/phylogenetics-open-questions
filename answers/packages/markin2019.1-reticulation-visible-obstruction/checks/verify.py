#!/usr/bin/env python3
"""Independent literal graph checks; no Lean execution and no reliance on claimed tables."""
from pathlib import Path
from collections import deque
import itertools,json,re
R=Path(__file__).resolve().parents[1]
w=json.loads((R/'checks/witness.json').read_text())
E={tuple(e) for e in w['edges']};V=set(range(w['vertices']));root=w['root']
leaf={int(k):v for k,v in w['leaves'].items()};retics=w['reticulations']
D=(R/'lean/VisibleObstruction/Defs.lean').read_text()
sourceE=re.search(r'def witness.*?edges := (.*?)\n  root',D,re.S).group(1)
assert E=={tuple(map(int,x)) for x in re.findall(r'\((\d+),(\d+)\)',sourceE)}
assert [leaf[i] for i in range(5)]==[9,10,11,12,13]

def parents(F,v):return {a for a,b in F if b==v}
def children(F,v):return {b for a,b in F if a==v}
def reachable(F,s):
    seen={s};queue=[s]
    for u in queue:
        for v in children(F,u):
            if v not in seen:seen.add(v);queue.append(v)
    return seen

def validate(F,tips):
    active={x for e in F for x in e}
    assert reachable(F,root)==active
    assert all(a<b for a,b in F)
    assert not parents(F,root) and len(children(F,root))==1
    for v in active-{root}:
        degree=(len(parents(F,v)),len(children(F,v)))
        assert degree in {(1,0),(1,2),(2,1)}
        assert (v in tips)==(degree==(1,0))
    return active

assert validate(E,set(leaf.values()))==V
assert [v for v in sorted(V) if len(parents(E,v))==2]==retics
assert all(parents(E,r)==set(p) for r,p in zip(retics,w['parents']))
for r,x in [(5,0),(8,3)]:
    F={e for e in E if r not in e}
    assert leaf[x] not in reachable(F,root)
assert children(E,4)==set(retics)

C=frozenset(w['C'])
hard={v:frozenset(x for x,z in leaf.items() if z in reachable(E,v)) for v in V}
candidates=sorted(e for e in E if hard[e[1]]==C)
assert candidates==[(1,4),(3,5),(4,5),(5,6)]
bridges=[]
for edge in E:
    F=E-{edge};U=F|{(v,u) for u,v in F}
    if edge[1] not in reachable(U,edge[0]):bridges.append(edge)
assert not set(candidates)&set(bridges)
tails={u for u,v in E if v in retics}
assert tails=={3,4,7}
assert not [(u,v) for u,v in E if u in tails and v in tails and len(parents(E,v))==1]

# Method A: all nonempty descendant-leaf sets in the switching graph.
def reach_clades(F):
    return frozenset(A for v in V if (A:=frozenset(x for x,z in leaf.items() if z in reachable(F,v))))

def suppress(F,v):
    pa,ch=parents(F,v),children(F,v)
    assert len(pa)==len(ch)==1
    return {e for e in F if v not in e}|{(next(iter(pa)),next(iter(ch)))}

# Method B: literal dead-branch pruning and unary suppression first.
def pruned_clades(F):
    F=set(F);tips=set(leaf.values())
    while True:
        active={x for e in F for x in e}
        dead={v for v in active-tips-{root} if not children(F,v)}
        if not dead:break
        F={e for e in F if not (set(e)&dead)}
    while True:
        active={x for e in F for x in e}
        unary=[v for v in active-tips-{root} if len(parents(F,v))==len(children(F,v))==1]
        if not unary:break
        F=suppress(F,unary[0])
    validate(F,tips)
    out=set()
    def walk(v):
        ch=children(F,v)
        if not ch:A=frozenset(x for x,z in leaf.items() if z==v)
        else:A=frozenset().union(*(walk(c) for c in ch))
        out.add(A);return A
    assert walk(root)==frozenset(leaf)
    return frozenset(out)

trivial={frozenset({i}) for i in range(5)}|{frozenset(range(5))}
Q=[frozenset(trivial|{frozenset(a) for a in row}) for row in
   [({1,2},{0,4},{0,3,4}),({1,2},{0,3},{0,3,4}),({0,3},{0,3,4},{0,1,3,4})]]
fourth=frozenset(trivial|{frozenset(a) for a in [{0,4},{0,1,4},{0,1,2,4}]})
expected={(False,False):fourth,(False,True):Q[2],(True,False):Q[0],(True,True):Q[1]}
switch_graphs={}
for bits in itertools.product([False,True],repeat=2):
    chosen={r:p[int(b)] for r,p,b in zip(retics,w['parents'],bits)}
    F={e for e in E if e[1] not in chosen or e[0]==chosen[e[1]]}
    assert reach_clades(F)==pruned_clades(F)==expected[bits]
    switch_graphs['sw'+''.join(str(int(b)) for b in bits)]=F
assert all(C in q for q in Q) and len(set(Q))==3
assert [[len(a^b) for b in Q] for a in Q]==[[0,2,4],[2,0,2],[4,2,0]]

# Check the separated competitor independently of the path tables.
G={(0,1),(1,2),(1,3),(2,11),(2,4),(3,4),(3,5),(4,10),
   (5,6),(5,7),(6,13),(6,8),(7,12),(7,8),(8,9)}
M=(R/'lean/VisibleObstruction/Main.lean').read_text()
body=re.search(r'def splitGall.*?edges := (.*?)\n  root',M,re.S).group(1)
assert G=={tuple(map(int,x)) for x in re.findall(r'\((\d+),(\d+)\)',body)}
assert validate(G,set(leaf.values()))==V
for r,x in [(4,1),(8,0)]:
    assert leaf[x] not in reachable({e for e in G if r not in e},root)
F=G-{(3,5)}
assert 5 not in reachable(F|{(v,u) for u,v in F},3)
assert {x for x,z in leaf.items() if z in reachable(G,5)}==C
split_graphs={'split0':G}
for i,(a,b) in enumerate([(2,6),(2,7),(3,7)]):
    F={(u,v) for u,v in G if u=={4:a,8:b}.get(v,u)}
    assert reach_clades(F)==pruned_clades(F)==Q[i]
    split_graphs['split'+str(i+1)]=F

# Verify the exact Lean reachability matrices and literal path witnesses.
T=(R/'lean/VisibleObstruction/Tables.lean').read_text()+M
mid={(0,1),(1,2),(1,3),(2,6),(2,7),(3,9),(3,4),(4,5),(4,8)}
count=0
for name,F in [('base',E),*switch_graphs.items(),('middle',mid),*split_graphs.items()]:
    n=10 if name=='middle' else 14
    mat=re.search(r'def '+name+r'Matrix.*?:= !\[(.*?)\]\n',T,re.S).group(1)
    rows=[set(map(int,re.findall(r'\d+',x))) for x in re.findall(r'\{([^}]+)\}',mat)]
    assert len(rows)==n
    pathbody=re.search(r'def '+name+r'Paths.*?match.*?with\n(.*?)\n\n',T,re.S).group(1)
    paths={(int(a),int(b)):list(map(int,re.findall(r'\d+',p))) for a,b,p in
           re.findall(r'\| (\d+), (\d+) => \[([^]]*)\]',pathbody)}
    for u in range(n):
        assert rows[u]==reachable(F,u)
        for v in rows[u]:
            p=paths.get((u,v),[]);now=u
            for z in p:assert (now,z) in F;now=z
            assert now==v
        count+=n

# Literal orchard reduction, independently deriving each next state.
O=(R/'lean/VisibleObstruction/OrchardDefs.lean').read_text()
states=[]
for k in range(7):
    body=re.search(r'def orchard'+str(k)+r'.*?:=\s*(.*?)(?:\n\n|\nend)',O,re.S).group(1)
    F={tuple(map(int,p)) for p in re.findall(r'\((\d+),(\d+)\)',body)}
    tips=set(map(int,re.findall(r'\d+',re.search(r'\},\s*\{([^}]+)\}\)',body,re.S).group(1))))
    validate(F,tips);states.append((F,tips))
assert states[0]==(E,set(leaf.values()))
for i,(x,y,kind) in enumerate([(12,9,'R'),(9,13,'C'),(13,10,'R'),(10,11,'C'),(12,13,'C'),(11,13,'C')]):
    F,tips=states[i];assert x in tips and y in tips
    px=next(iter(parents(F,x)));py=next(iter(parents(F,y)))
    if kind=='C':
        assert px==py and children(F,px)=={x,y}
        G=suppress(F-{(px,x)},px);tips=tips-{x}
    else:
        assert len(parents(F,px))==2 and py in parents(F,px)
        assert children(F,px)=={x} and children(F,py)=={y,px}
        G=suppress(suppress(F-{(py,px)},px),py)
    assert (G,tips)==states[i+1]
assert states[-1]==({(0,13)},{13})
print('PASS: graph validity, visible reticulations, all 15 edge deletions and four C-cut candidates')
print(f'PASS: rigid and separated displays agree by both graph methods; {count} Lean matrix entries and every positive path checked')
print('PASS: exact 3-by-3 RF matrix; no eligible ordering path; six literal orchard reductions and seven valid states')
