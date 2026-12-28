#!/usr/bin/env python3
"""Independent exact checks. These complement, and do not compile, the Lean project."""
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
import sympy as sp
from certificate import *

counts={}
a,b,x,y,z,w,c=sp.symbols('a b x y z w c')
pair=(a*a+b*b)*(x*y+z*w)-2*a*b*(x*z+y*w)
triple=(a+b)**2*(x*y+z*w)-2*a*b*(x+y)*(z+w)
assert sp.expand(pair-((b*x-a*w)*(b*y-a*z)+(b*w-a*x)*(b*z-a*y)))==0
assert sp.expand(triple-((b*x-a*y)*(b*y-a*x)+(b*z-a*w)*(b*w-a*z)+a*b*(x+y-z-w)**2))==0
counts['symbolic_sos']=2

# Literal hidden-vertex pruning, not an inverse-transform implementation.
raw=0
for aa,bb,cc in ((F(1,5),F(4,5),F(4,5)),(F(1,3),F(2,3),F(8,9)),(F(1,7),F(5,7),F(3,4))):
    for p in endpoints(aa,bb,cc):
        for T in range(3):
            pr=[]
            for s in SIGNS:
                value=pruning(p,s,T)
                assert value==inverse(fourier(p,T),s)
                assert value>0
                pr.append(value);raw+=1
            assert sum(pr)==1
counts['hidden_root_pattern_equalities']=raw

# The equality characterization is tested on a grid containing interior points.
poly=0;eq=0
for aa,bb in ((F(1,5),F(4,5)),(F(1,3),F(2,3)),(F(1,10),F(7,10))):
    grid=[aa+(bb-aa)*F(k,4) for k in range(5)]
    for xx,yy,zz,ww in product(grid,repeat=4):
        val=(aa+bb)**2*(xx*yy+zz*ww)-2*aa*bb*(xx+yy)*(zz+ww)
        assert val>=0
        expected={xx,yy}=={aa,bb} and {zz,ww}=={aa,bb}
        assert (val==0)==expected
        eq+=expected;poly+=1
counts['interior_grid_sos_and_equality_checks']=poly
counts['grid_equality_cases']=eq

# Exact threshold, boundary, and strict-interior fixtures.
fixtures=0
for aa,bb in ((F(1,5),F(4,5)),(F(1,3),F(2,3)),(F(1,7),F(5,7)),(F(1,4),F(3,4))):
    threshold=4*aa*bb/(aa+bb)**2
    for cc in (threshold/2,threshold,(1+threshold)/2):
        res=certificate(aa,bb,threshold/4,cc)
        assert res['status']==('empty' if cc<threshold else 'boundary' if cc==threshold else 'interior')
        if cc==threshold:
            assert res['fourier']==(F(1),)+(aa*bb,)*6+((aa*bb)**2,)
            assert all(ws[i]==(F(1,4) if i in BALANCED else 0) for ws in res['weights_by_topology'] for i in range(16))
        if cc>threshold:
            assert all(min(ws)>0 for ws in res['weights_by_topology'])
        fixtures+=1
counts['phase_fixtures']=fixtures

# All 128 corners of the certified seven-dimensional common box.
aa,bb,lo,cc=map(F,('1/5','4/5','1/5','4/5'))
res=certificate(aa,bb,lo,cc);eps=res['certified_closed_cube_radius']
corner=0;minweight=F(1)
for s in product((-1,1),repeat=7):
    pert=(F(0),)+tuple(eps*t for t in s)
    rr=certificate(aa,bb,lo,cc,pert)
    for T in range(3):
        assert rr['budgets'][T]<rr['uniform_share']
        assert min(rr['weights_by_topology'][T])>0
        minweight=min(minweight,*rr['weights_by_topology'][T])
    corner+=1
counts['seven_dimensional_box_corners']=corner
counts['corner_topology_certificates']=3*corner

# A deterministic positive inward step keeps the strict phase and makes all five
# component fidelities interior to the originally supplied intervals.
inward=0
for aa,bb in ((F(1,5),F(4,5)),(F(1,3),F(2,3)),(F(1,7),F(5,7))):
    thr=4*aa*bb/(aa+bb)**2
    cc=(1+thr)/2;ll=thr/3
    step=inward_step(aa,bb,ll,cc)
    rr=certificate(aa+step,bb-step,ll,cc-step)
    assert rr['status']=='interior' and step>0
    for pp in rr['components']:
        assert all(aa<x<bb for x in pp[:4])
        assert ll<pp[4]<cc
    inward+=1
counts['strict_inward_fixtures']=inward
# Restore the published example, after the inward loop.
aa,bb,lo,cc=map(F,('1/5','4/5','1/5','4/5'))

# Symbolic unique weights at the boundary after grouping the four forced components.
u,v,ww,zz=sp.symbols('u v w z')
M=sp.Matrix([[1,1,1,1],[a*a,a*b,a*b,b*b],[a*b,a*a,b*b,a*b],[a*b,b*b,a*a,a*b]])
assert sp.factor(M.det())==-(a-b)**4*(a+b)**2
counts['symbolic_boundary_rank']=1

output={'status':'passed','counts':counts,'example':{
    'a':str(aa),'b':str(bb),'lo':str(lo),'c':str(cc),'threshold':str(res['threshold']),
    'uniform_share':str(res['uniform_share']),'common_fourier':list(map(str,res['fourier'])),
    'certified_closed_cube_radius':str(eps),'minimum_weight_over_all_box_corners':str(minweight)}}
path=Path(__file__).resolve().parent/'verification.json'
path.write_text(json.dumps(output,indent=2)+'\n')
print(json.dumps(output,indent=2))
