"""Independent MSS audit: binary leaf insertion, edge contractions, graph BFS."""
import ast, itertools, json
from collections import deque, Counter
from pathlib import Path

def canonical(t):
    if isinstance(t, int): return t
    return tuple(sorted((canonical(x) for x in t), key=repr))

def insert(t, x):
    yield canonical((t, x))
    if not isinstance(t, int):
        for i, child in enumerate(t):
            for s in insert(child, x):
                yield canonical(t[:i]+(s,)+t[i+1:])

def contract_once(t):
    if isinstance(t, int): return
    for i, child in enumerate(t):
        if not isinstance(child, int):
            yield canonical(t[:i]+child+t[i+1:])
            for s in contract_once(child):
                yield canonical(t[:i]+(s,)+t[i+1:])

def graph_distance_vector(t, n):
    adjacency = {}
    nxt = n+1
    def edge(a,b):
        adjacency.setdefault(a, set()).add(b)
        adjacency.setdefault(b, set()).add(a)
    def build(t):
        nonlocal nxt
        if isinstance(t,int): return t
        v=nxt; nxt+=1
        for child in t: edge(v,build(child))
        return v
    edge(build(t),n)
    ans=[]
    for i in range(n+1):
        d={i:0};q=deque([i])
        while q:
            a=q.popleft()
            for b in adjacency[a]:
                if b not in d: d[b]=d[a]+1;q.append(b)
        ans.extend(d[j] for j in range(i+1,n+1))
    return tuple(ans)

def clades(t):
    if isinstance(t,int): return {t}, []
    parts=[clades(x) for x in t]
    U=set().union(*(x[0] for x in parts))
    return U,[U]+[c for _,cs in parts for c in cs]

def triple(t,a,b,c):
    return any(a in S and b in S and c not in S for S in clades(t)[1])

ROOT = Path(__file__).resolve().parent
w=json.loads((ROOT/'witness.json').read_text())
inputs=[canonical(ast.literal_eval(t)) for t in w['inputs']]
target=canonical(ast.literal_eval(w['opts'][0])); n=w['n']
B={0}
for x in range(1,n): B={u for t in B for u in insert(t,x)}
all_trees=set(B);todo=list(B)
while todo:
    t=todo.pop()
    for u in contract_once(t):
        if u not in all_trees: all_trees.add(u);todo.append(u)
V=[graph_distance_vector(t,n) for t in inputs]
scored=[]
for t in all_trees:
    d=graph_distance_vector(t,n)
    individual=tuple(sum(abs(x-y) for x,y in zip(d,v)) for v in V)
    scored.append((sum(individual),repr(t),individual,t))
scored.sort(key=lambda x:(x[0],x[1]))
assert len(B)==945 and len(all_trees)==2752
assert scored[0][3]==target and scored[0][0]==54 and scored[1][0]>54
assert all(triple(t,0,1,2) for t in inputs)
assert triple(target,0,2,1)
cone_counts={65:0,95:0}
basis=((4,11,-12),(-3,6,-2),(-11,9,3),(2,-4,3))
for _,_,individual,t in scored:
    x,y,z=(individual[0]-22,individual[1]-8,individual[2]-24)
    u=(5*(2*x+y),15*x+36*y+38*z,0,50*x+44*y+57*z)
    if min(u)>=0:
        scale=95
    else:
        scale=65
        u=(0,13*(3*x+3*y+2*z),5*(-2*x-y),36*x+31*y+39*z)
    assert min(u)>=0
    assert t==target or sum(u)>0
    assert all(scale*d==sum(u[j]*basis[j][i] for j in range(4))
               for i,d in enumerate((x,y,z)))
    cone_counts[scale]+=1
assert cone_counts=={65:20,95:2732}
result={'dual_cone_cases':cone_counts,'binary_trees':len(B),'all_trees':len(all_trees),
 'optimum':scored[0][:3],'runner_up':scored[1][:3],
 'input_vectors':V,'target_vector':graph_distance_vector(target,n),
 'score_histogram':dict(sorted(Counter(s[0] for s in scored).items())),
 'all_inputs_display_01_2':True,'unique_optimum_displays_02_1':True}
(ROOT/'independent_graph_report.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
