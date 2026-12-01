#!/usr/bin/env python3
"""Independent exact tests; not a replacement for the induction or Lean kernel."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json,random
from solver import Program,prune,site_probs,edge_count,fork_count,kernel

COUNTS={}
def check(label,claim):
    COUNTS[label]=COUNTS.get(label,0)+1
    if not claim:raise AssertionError(label)

def parameters(t,grid):
    if isinstance(t,int):yield None;return
    L,R=list(parameters(t[0],grid)),list(parameters(t[1],grid))
    for u,p,v,q in product(grid,L,grid,R):yield (u,p,v,q)

def literal(t,rows,r,p):
    """Sum over all vertex assignments independently of pruning and transition()."""
    vertices=[];edges=[];leaf=[]
    def walk(t,p):
        v=len(vertices);vertices.append(v)
        if isinstance(t,int):leaf.append((v,t));return v
        u,L,w,R=p
        a=walk(t[0],L);b=walk(t[1],R)
        edges.extend([(v,a,u),(v,b,w)])
        return v
    root=walk(t,p)
    intern=[v for v in vertices if v not in {v for v,_ in leaf}]
    out=[]
    for j in range(len(rows[0])):
        total=Q(0)
        for states in product(range(r),repeat=len(intern)):
            z=dict(zip(intern,states));z.update({v:rows[i][j] for v,i in leaf})
            term=Q(1,r)
            for a,b,u in edges:
                term*=((1-u)+u/r if z[a]==z[b] else u/r)
            total+=term
        out.append(total)
    return tuple(out)

def round_params(t,p,H):
    if isinstance(t,int):return None
    u,L,v,R=p
    def g(u):
        s=Q(1,H)+(1-Q(1,H))*u
        z=(H*H*s).numerator//(H*H*s).denominator
        return Q(z,H*H)
    return (g(u),round_params(t[0],L,H),g(v),round_params(t[1],R,H))

rng=random.Random(20261129)
# All rows fully observed, including repeated taxa in different subtrees.
cases=[(2,2,(0,1),((0,0),(1,0))),
       (2,2,((0,1),2),((0,0),(1,0),(0,1))),
       (2,2,((0,1),(2,3)),((0,0),(1,0),(0,1),(1,1))),
       (2,2,((0,1),(2,3)),((0,0),(1,1),(0,0),(1,1))),
       (3,2,((0,1),2),((0,0),(1,2),(2,1))),
       (4,2,(0,1),((0,1),(2,1))),
       (2,3,(0,1),((0,0),(1,0)))]
for r,H,t,rows in cases:
    prog=Program(t,rows,r,H);tab=prog.table();E=edge_count(t);I=fork_count(t)
    check('state_count',len(tab)<=(prog.B+2)**(r*prog.k))
    check('bin_depth',prog.a**prog.B <= Q(1,r*H)**(E+1))
    check('nonempty',bool(tab))
    for x in tab:
        check('witness',x.msg==prune(t,rows,r,x.params))
        check('literal_probability',site_probs(x.msg,r)==literal(t,rows,r,x.params))
        for row in x.msg:
            check('sum_upper',sum(row)<=1)
            for y in row:
                check('positive_message',Q(1,r*H)**E<=y<=1)
                z=prog.bucket(y)
                check('bucket_bracket',prog.a*y<=prog.a**z<=y)
    for p in parameters(t,prog.grid):
        msg=prune(t,rows,r,p)
        check('grid_coverage',any(all(y>=prog.a**I*x for rr,ss in zip(c.msg,msg)
                                    for y,x in zip(rr,ss)) for c in tab))
    counts=(10**500+37,10**700+123)
    win=prog.choose(tab,counts)
    best=min(sum(c*prog.bucket(p) for c,p in zip(counts,site_probs(x.msg,r))) for x in tab)
    check('binary_multiplicity_score',sum(c*prog.bucket(p) for c,p in
          zip(counts,site_probs(win.msg,r)))==best)
    # The root comparison uses integer scores. Verify its exact geometric product
    # equivalence on small counts only, to avoid materializing huge powers.
    tiny=(2,3)
    w=prog.choose(tab,tiny)
    wl=Q(1)
    for c,p in zip(tiny,site_probs(w.msg,r)):wl*=p**c
    for x in tab:
        xl=Q(1)
        for c,p in zip(tiny,site_probs(x.msg,r)):xl*=p**c
        check('root_selection_factor',wl>=prog.a**sum(tiny)*xl)
    for _ in range(15):
        def random_p(t):
            if isinstance(t,int):return None
            return (Q(rng.randrange(101),100),random_p(t[0]),
                    Q(rng.randrange(101),100),random_p(t[1]))
        p=random_p(t);g=round_params(t,p,H)
        ref=prune(t,rows,r,p);rnd=prune(t,rows,r,g)
        factor=(1-Q(1,H))**(2*E)
        for A,B in zip(ref,rnd):
            for x,y in zip(A,B):check('continuous_rounding',y>=factor*x)
        check('continuous_table_coverage',any(all(y>=factor*prog.a**I*x
              for rr,ss in zip(c.msg,ref) for y,x in zip(rr,ss)) for c in tab))

try:
    prog.choose(tab,(1.5,2))
except ValueError:
    check('fractional_count_rejected',True)
else:
    check('fractional_count_rejected',False)

# Universal one-edge arithmetic on a dense rational set; all state pairs.
for r,H in product([2,3,4,7],[2,3,5,13]):
    for num in range(101):
        u=Q(num,100);s=Q(1,H)+(1-Q(1,H))*u
        z=(H*H*s).numerator//(H*H*s).denominator;g=Q(z,H*H)
        check('grid_membership',H<=z<=H*H)
        for a,b in product(range(r),repeat=2):
            check('one_edge_domination',kernel(r,g,a,b)>=(1-Q(1,H))**2*kernel(r,u,a,b))

# Parameter choices and deterministic coefficient in the final error bound.
for E,den in product(range(101),[1,2,3,7,101,10007]):
    eps=Q(1,den);H=12*(E+1)*den
    check('precision_budget',Q(5*E+1,H)<=eps/2)

report={'status':'passed','assertions':sum(COUNTS.values()),'checks':COUNTS,
        'grid_cases':len(cases),'lean_compiled':False,
        'scope':'Exact rational finite checks plus source review; no kernel verification.'}
Path(__file__).with_name('verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
