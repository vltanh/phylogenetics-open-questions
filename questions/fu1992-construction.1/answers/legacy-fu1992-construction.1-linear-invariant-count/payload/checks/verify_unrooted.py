from pathlib import Path
from functools import lru_cache
from itertools import product
from collections import Counter
import json
import runpy
import re
import sympy as sp

ROOT=Path(__file__).resolve().parents[1]
ALGORITHM=runpy.run_path(str(ROOT/'algorithm/count_invariants.py'))
TAB=ALGORITHM['PACKET_TABLE']; PAIRS=ALGORITHM['PACKET_KINDS_MASKS']; LEAVES=[7,10,8,9]
NAMES=ALGORITHM['PACKET_NAMES']
source=(ROOT/'lean/TransversionCount/UnrootedDefs.lean').read_text()
table_source=source.split('def merge : Packet')[1].split('def ofLetter')[0]
entries=re.findall(r'\| \.(\w+), \.(\w+) => \.(\w+)',table_source)
assert len(entries)==121
for a,b,c in entries:
    assert TAB[NAMES.index(a)][NAMES.index(b)]==NAMES.index(c)


def accepted(q): return bool(PAIRS[q][1]&2)

def merge(a,b):
    if a==0 or b==0:return 0
    if a==1:return b
    if b==1:return a
    if {a,b}=={2,3}:return 0
    return 4

for a,b,s in product(range(11),range(11),range(5)):
    ka,fa=PAIRS[a];kb,fb=PAIRS[b];k,f=PAIRS[TAB[a][b]]
    assert k==merge(ka,kb)
    expected=merge(s,k)==0 and bool(fa&(1<<merge(s,kb))) and bool(fb&(1<<merge(s,ka)))
    assert bool(f&(1<<s))==expected
for a,b,c in product(range(11),repeat=3):
    assert accepted(TAB[TAB[a][b]][c])==accepted(TAB[a][TAB[b][c]])

@lru_cache(None)
def shapes(n):
    if n==1:return (None,)
    return tuple(sorted({tuple(sorted((l,r),key=repr)) for a in range(1,n//2+1)
                         for l in shapes(a) for r in shapes(n-a)},key=repr))

def packet(t,w,i=0):
    if t is None:return LEAVES[w[i]],i+1
    a,i=packet(t[0],w,i);b,i=packet(t[1],w,i)
    return TAB[a][b],i

@lru_cache(None)
def dynamic(t):
    if t is None:return Counter(LEAVES)
    out=Counter()
    for a,x in dynamic(t[0]).items():
        for b,y in dynamic(t[1]).items():out[TAB[a][b]]+=x*y
    return out

def graph(t):
    adj={}; labels={}; next_id=iter(range(10000));next_leaf=iter(range(10000))
    def build(t):
        v=next(next_id);adj[v]=[]
        if t is None:labels[v]=next(next_leaf)
        else:
            for child in t:
                u=build(child);adj[v].append(u);adj[u].append(v)
        return v
    root=build(t)
    if t is not None:
        a,b=adj.pop(root)
        adj[a].remove(root);adj[b].remove(root)
        adj[a].append(b);adj[b].append(a)
    edges=[(v,u) for v in adj for u in adj[v] if v<u]
    return adj,labels,edges

def root_lca_witness(adj,labels,edge,w):
    def walk(v,parent):
        if v in labels:
            x=w[labels[v]]
            return ([] if x==0 else [x]),False
        active=[];found=False
        for u in adj[v]:
            if u==parent:continue
            aa,ff=walk(u,v);active+=aa;found|=ff
        return active,found or sorted(active)==[2,3]
    a,b=edge;aa,af=walk(a,b);bb,bf=walk(b,a)
    return af or bf or sorted(aa+bb)==[2,3]

# Symbolic eleven-component caterpillar transfer, with A standing for 4^n.
n,A=sp.symbols('n A')
Z=(2*A-9*n**2+3*n-2)/27
P=(4*A+9*n**3-45*n**2+24*n-4)/81
Q=(2*A-9*n**3+18*n**2-15*n-2)/81
F=(7*A-12*n-7)/9
vector=sp.Matrix([Z,P,P,n*(n-1),Q,Q,0,1,n,n,F])
transfer=sp.zeros(11)
for a in LEAVES:
    for b in range(11):transfer[TAB[a][b],b]+=1
following=vector.subs({n:n+1,A:4*A},simultaneous=True)
assert all(sp.expand(x)==0 for x in following-transfer*vector)
closed=(4*A-18*n**3+117*n**2-111*n-4)/81
assert sp.expand(vector[3]+vector[4]+vector[5]+vector[6]-closed)==0
assert vector.subs({n:1,A:4})==sp.Matrix(ALGORITHM['LEAF_PACKETS'])

cases=0;root_tests=0;rows=[]
for n in range(1,8):
    dims=[]
    for t in shapes(n):
        adj,labels,edges=graph(t)
        if n>1:assert len(edges)==2*n-3
        observed=0
        for w in product(range(4),repeat=n):
            q,_=packet(t,w)
            literal=bool(edges) and all(root_lca_witness(adj,labels,e,w) for e in edges)
            assert accepted(q)==literal,(t,w,q,literal)
            observed+=literal;cases+=1;root_tests+=len(edges)
        assert observed==sum(v for q,v in dynamic(t).items() if accepted(q))
        dims.append(observed)
    rows.append({'leaves':n,'rooted_reference_shapes':len(shapes(n)),'weak_dimensions':sorted(set(dims))})
    print(rows[-1],flush=True)
result={'status':'passed','scope_status':'Partial for catalogue; exact weak-intersection model',
        'packet_transition_cases':605,'lean_python_table_entries_match':121,
        'symbolic_caterpillar_transfers':11,'weak_caterpillar_closed_form':True,'root_rotation_cases':1331,
        'word_shape_cases':cases,'physical_root_edge_tests_upper_bound':root_tests,
        'method':'Suppress the reference degree-two root; enumerate physical graph edges; apply independent source LCA witness at each actual rooting.',
        'rows':rows,'lean_compiled':False}
(ROOT/'checks/unrooted-results.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
