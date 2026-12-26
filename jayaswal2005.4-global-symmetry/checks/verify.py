#!/usr/bin/env python3
"""Independent exact arithmetic and algorithmic checks; does not compile Lean."""
from fractions import Fraction as F
from itertools import permutations, product
from pathlib import Path
import importlib.util
import json
import random

ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('solver',ROOT/'src/global_symmetry.py')
solver=importlib.util.module_from_spec(spec);spec.loader.exec_module(solver)
A=[[94,1,2,3],[1,90,4,5],[2,4,88,6],[3,5,6,86]]
B=[[68,15,1,16],[15,64,8,13],[1,8,89,2],[16,13,2,69]]
H=[[0,1,-1,0],[-1,0,1,0],[1,-1,0,0],[0,0,0,0]]
P=list(permutations(range(4))); identity=(0,1,2,3); trap=(0,1,3,2)

def cost(q,s,t):
    return sum((q[s[i]][t[j]]-q[s[j]][t[i]])**2 for i in range(4) for j in range(4))

def coeff(s,t):
    a=2*cost(A,s,identity)+2*cost(A,t,identity)+cost(B,s,t)
    b=sum(2*(A[s[i]][j]-A[s[j]][i])*(H[s[i]][j]-H[s[j]][i]) for i in range(4) for j in range(4))
    c=cost(H,s,identity)
    return a,b,c

assert coeff(identity,identity)==(0,0,24)
assert coeff(trap,trap)==(64,0,16)
global_margin=min(a-abs(b)-abs(c-24) for s,t in product(P,repeat=2)
                  if (s,t)!=(identity,identity) for a,b,c in [coeff(s,t)])
local_margin=min(a-64-abs(b)-abs(c-16) for s,t in
                 [(p,trap) for p in P if p!=trap]+[(trap,p) for p in P if p!=trap]
                 for a,b,c in [coeff(s,t)])
assert global_margin==40 and local_margin==384
# Exact polynomial coefficients, recorded in independently regenerable JSON.
certificate={"identity":[0,0,24],"trap":[64,0,16],
             "global_margin":global_margin,"coordinate_margin":local_margin,
             "coefficients":[{"left":s,"right":t,"coefficients":coeff(s,t)}
                             for s,t in product(P,repeat=2)]}
assert json.loads(json.dumps(certificate))==json.loads((ROOT/'checks/coefficient-certificate.json').read_text())
# Verify matrix consistency, positivity, actual costs and global solver.
matrix_cases=0
for t in [F(0),F(1,100),F(1,3),F(1,2),F(99,100)]:
    At=[[F(A[i][j])+t*H[i][j] for j in range(4)] for i in range(4)]
    mats=[At,A,A,A,B]
    for q in mats:
        assert all(x>0 for row in q for x in row)
        assert all(sum(row)==100 for row in q)
        assert all(sum(q[i][j] for i in range(4))==100 for j in range(4))
    vertices=['u','v','a','b','c','d']; edges=[('u','a'),('u','b'),('v','c'),('v','d'),('u','v')]
    data={"alphabet_size":4,"vertices":vertices,"leaves":['a','b','c','d'],
          "edges":[{"ends":list(e),"joint":[[str(F(x,400)) for x in row] for row in q]}
                   for e,q in zip(edges,mats)]}
    if t==F(1,2):assert data==json.loads((ROOT/'checks/example.json').read_text())
    vs,es,ds,cs=solver.matrix_problem(data)
    sol=solver.all_root_minima(vs,es,ds,cs)
    assert solver.verify_certificate(vs,es,ds,cs,sol)
    assert set(sol['scores'].values())=={24*t*t/F(160000)}
    for s,u in product(P,repeat=2):
        literal=cost(At,s,identity)+cost(A,s,identity)+2*cost(A,u,identity)+cost(B,s,u)
        a,b,c=coeff(s,u)
        assert literal==a+b*t+c*t*t
        matrix_cases+=1
# Exhaustive independent checks of all-root values for genuinely directed costs.
rng=random.Random(20261129)
root_instances=0; assignments=0; table_evaluations=0
for rep in range(40):
    n=rng.randint(2,6); vs=list(range(n)); es=[(i,rng.randrange(i)) for i in range(1,n)]
    ds={v:list(range(rng.randint(1,3))) for v in vs}
    cs={(u,v):[[F(rng.randint(-9,15),rng.randint(1,5)) for _ in ds[v]] for _ in ds[u]]
        for a,b in es for u,v in [(a,b),(b,a)]}
    sol=solver.all_root_minima(vs,es,ds,cs)
    assert solver.verify_certificate(vs,es,ds,cs,sol)
    assert sol['evaluations']==2*sum(len(ds[u])*len(ds[v]) for u,v in es)
    table_evaluations+=sol['evaluations']
    for root in vs:
        brute=None
        for x in product(*(ds[v] for v in vs)):
            val=solver.energy(vs,es,cs,dict(zip(vs,x)),root)
            brute=val if brute is None else min(brute,val)
            assignments+=1
        assert brute==sol['scores'][root]
        root_instances+=1
# Direct latent-state summation confirms the two gauges have identical complete
# leaf laws; this is not just equality of pairwise summaries.
for leaf in product(range(4),repeat=4):
    def law(s,u):
        # Full hidden permutation changes all incident matrices consistently.
        return sum(F(A[s[i]][leaf[0]],100)*F(A[s[i]][leaf[1]],100)*
                   F(B[s[i]][u[j]],100)*F(A[u[j]][leaf[2]],100)*
                   F(A[u[j]][leaf[3]],100)/4 for i,j in product(range(4),repeat=2))
    assert law(identity,identity)==law(trap,trap)
print(json.dumps({"finite_permutation_coefficients":576,"global_comparisons":575,
    "one_coordinate_comparisons":46,"global_gap":global_margin,"coordinate_gap":local_margin,
    "matrix_polynomial_comparisons":matrix_cases,"all_root_bruteforce_instances":root_instances,
    "bruteforce_assignments":assignments,"directed_candidate_evaluations":table_evaluations,
    "full_leaf_law_equalities":256,"lean_compiled":False},indent=2))
