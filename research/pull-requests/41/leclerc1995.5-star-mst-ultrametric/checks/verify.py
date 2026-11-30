#!/usr/bin/env python3
"""Independent exact-rational finite checks. These do not replace the uniform proof."""
from fractions import Fraction as F
from itertools import product,combinations
from reduction import matrix,ultra,fourpoint,triangle,extend,normalize,recover,cost

def prufer_edges(code,n):
    deg=[1]*n
    for x in code:deg[x]+=1
    edges=[]
    for x in code:
        y=next(i for i in range(n) if deg[i]==1)
        edges.append((x,y));deg[x]-=1;deg[y]-=1
    a,b=[i for i in range(n) if deg[i]==1]
    return edges+[(a,b)]

stats={}
# Test the characterization independently with the complete four-point predicate,
# including non-ultrametric candidates and both interval boundaries.
count=0
for vals in product([F(0),F(2),F(3),F(4),F(5),F(6),F(7)],repeat=3):
    u=matrix(3,vals);t=extend(u)
    left=triangle(t) and fourpoint(t) and all(v>=3 for v in vals)
    right=ultra(u) and all(3<=v<=6 for v in vals)
    assert left==right
    count+=1
stats['full_four_point_characterization']=count

# All four-taxon ultrametrics on a source grid; additional source values beyond B
# test that clipping an unrestricted candidate never increases loss.
src=[];bounded=[]
for vals in product([F(0),F(1),F(2),F(3)],repeat=6):
    u=matrix(4,vals)
    if ultra(u):
        src.append(u)
        if max(vals)<=2:bounded.append(u)
# A target grid containing both useful image values and out-of-data-range values.
target=[]
for vals in product([F(3),F(4),F(9,2),F(5),F(6)],repeat=6):
    v=matrix(4,vals)
    if ultra(v):target.append(extend(v))

# Candidate-for-candidate recovery and scaling, on nonuniform weights including zeros.
data=[matrix(4,v) for v in product([F(1),F(2)],repeat=6)]
recovery_count=0
for q,d in enumerate(data):
    dt,B=normalize(d,F(2))
    assert triangle(dt)
    assert all(dt[i][j]<dt[i][k]+dt[k][j]
               for i,j,k in product(range(5),repeat=3) if len({i,j,k})==3)
    weights=[[F(0) if i==j else F(1+(i+j+q)%3) for j in range(4)] for i in range(4)]
    wt=[[F(1)]*5]+[[F(1)]+row for row in weights]
    for t in target:
        u=recover(t,B)
        assert ultra(u)
        assert cost(d,u,weights)<=B**2*cost(dt,t,wt)
        recovery_count+=1
    for u in src:
        uc=[[min(F(2),x) for x in row] for row in u]
        assert ultra(uc) and cost(d,uc,weights)<=cost(d,u,weights)
    # Exhaustive finite optimization on both grids, including feasible outliers.
    best_source=min(cost(d,u) for u in src)
    best_target=min(cost(dt,t) for t in target)
    assert best_source==B**2*best_target
stats['source_ultrametrics']=len(src)
stats['target_ultrametrics']=len(target)
stats['weighted_recovery_checks']=recovery_count
stats['exact_grid_optimum_comparisons']=len(data)

# Check unique input-star MST by all labelled spanning trees, not a cycle test.
mst_checks=0
for d in data[::8]:
    t,_=normalize(d,F(2));n=len(t)
    values=[sum(t[i][j] for i,j in prufer_edges(code,n)) for code in product(range(n),repeat=n-2)]
    assert min(values)==3*(n-1) and values.count(min(values))==1
    mst_checks+=len(values)
stats['enumerated_spanning_trees']=mst_checks

# Negative controls: fixing all spokes alone does NOT impose the requested MST.
u=matrix(3,[F(1),F(4),F(4)])
assert ultra(u) and fourpoint(extend(u)) and triangle(extend(u))
assert not all(v>=3 for row in u for v in row if v)
print(stats)
print('All exact checks passed. Lean compilation / kernel / Palomar: not run.')
