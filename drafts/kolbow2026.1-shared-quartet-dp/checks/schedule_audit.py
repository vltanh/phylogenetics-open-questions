"""Independent coordinating-agent test of legal schedule invariance."""
import sys,random,json
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from quartet_dp import Node,SharedQuartetDP
oldparents=[(),(0,),(0,),(1,2),(1,),(2,4),(3,),(4,),(5,),(6,),(6,)]
parents=[(),(0,)]+[tuple(p+1 for p in ps) for ps in oldparents[1:]]+[(0,)]
nodes=[Node(p,tuple(Q(1+(2*v+j)%6,7) for j in range(len(p))),Q(1+(v%4),5)) for v,p in enumerate(parents)]
quartets=list(combinations((8,9,10,11,12),4))
dp=SharedQuartetDP(nodes)
base={q:dp.cf(q) for q in quartets}
rng=random.Random(20261129)
orders=set()
for trial in range(256):
    order=[];remaining=set(range(len(nodes)))
    while remaining:
        ready=[v for v in sorted(remaining) if all(p in order for p in parents[v])]
        take=rng.choice(ready);order.append(take);remaining.remove(take)
    orders.add(tuple(order))
for order in orders:
    pos={v:i for i,v in enumerate(order)}
    changed=[Node(tuple(pos[p] for p in nodes[v].parents),nodes[v].survival,nodes[v].gamma) for v in order]
    dp=SharedQuartetDP(changed)
    for q in quartets:
        got=dp.cf(tuple(pos[v] for v in q))
        assert got==base[q],(order,q,got,base[q])
print(json.dumps({'different_valid_schedules':len(orders),'comparisons':len(orders)*len(quartets),
                 'exact_CF':{str(q):[str(x) for x in cf] for q,cf in base.items()},'passed':True},indent=2))
