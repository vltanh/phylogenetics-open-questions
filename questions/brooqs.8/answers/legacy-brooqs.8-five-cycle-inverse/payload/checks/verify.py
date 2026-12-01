#!/usr/bin/env python3
"""Independent symbolic identities plus exact rational grid and wrong-order checks."""
from fractions import Fraction as Q
from itertools import combinations,product
from pathlib import Path
import json
import sympy as s
from five_cycle import quartet_matrix,contrasts,chart,ordered_inverse,recover,ORDERS

g,x,y,z,t=s.symbols('g x y z t')
A=(1-g)*(1-y)*(z+3);B=(1-g)*(y+3)*(1-z)
C=g*(y+3)*(1-x);D=g*(1-y)*(x+3)
F=quartet_matrix(g,x,y,z)
assert all(s.expand(v)==0 for v in F-chart(A,B,C,D,0))
assert all(s.expand(v)==0 for v in s.Matrix(contrasts(F))-s.Matrix([A,B,0,C,D]))
S,T=A+D,B+C;w=g*x+(1-g)*z
assert s.expand(4*t*t+(8+S-T)*t+3*S+T-12-4*(t-y)*(t+2+w))==0
AA,BB,CC,DD,EE=s.symbols('A B C D E')
H=chart(AA,BB,CC,DD,EE)
assert all(s.simplify(sum(H.row(i))-4)==0 for i in range(5))
assert all(s.simplify(v)==0 for v in s.Matrix(contrasts(H))-s.Matrix([AA,BB,EE,CC,DD]))
cert=[]
for o in ORDERS[1:]:
 ds=contrasts(chart(AA,BB,CC,DD,0).extract(o,o))
 witnesses=[(k,v) for k,v in enumerate(ds) if v!=0 and
            all(s.expand(v).coeff(u)<=0 for u in (AA,BB,CC,DD)) and
            v.subs({AA:0,BB:0,CC:0,DD:0})==0]
 assert witnesses
 cert.append({'order':o,'index':witnesses[0][0],'negative':str(witnesses[0][1])})

# Independent Fraction implementation: no symbolic inverse calls in its forward map.
def forward(p):
 gg,xx,yy,zz=p; out=[[Q(0) for _ in range(5)] for _ in range(5)]
 for prob,pos in ((gg,[1,1,2,3,4]),(1-gg,[4,1,2,3,4])):
  for q in combinations(range(5),4):
   o=sorted(q,key=lambda i:(pos[i],i)); tt=Q(1)
   for edge in [xx,yy,zz][pos[o[1]]-1:pos[o[2]]-1]:tt*=edge
   major={frozenset(o[:2]),frozenset(o[2:])}
   for i,j in combinations(q,2):
    v=prob*((1-2*tt/3) if frozenset((i,j)) in major else tt/3)
    out[i][j]+=v;out[j][i]+=v
 return out

def ds(F):return [F[i][(j+1)%5]+F[(i+1)%5][j]-F[i][j]-F[(i+1)%5][(j+1)%5]
                  for i,j in [(0,2),(0,3),(1,3),(1,4),(2,4)]]

grid=[Q(1,10),Q(1,4),Q(1,2),Q(3,4),Q(9,10)]
profiles=[]; orderchecks=0
for p in product(grid,repeat=4):
 f=forward(p);aa,bb,ee,cc,dd=ds(f);gg,xx,yy,zz=p;ss,tt=aa+dd,bb+cc
 assert ee==0 and min(aa,bb,cc,dd)>0 and 3*ss+tt<12
 assert 4*yy*yy+(8+ss-tt)*yy+3*ss+tt-12==0
 assert (dd/(1-yy)+cc/(yy+3))/4==gg
 assert 1-cc/(gg*(yy+3))==xx and 1-bb/((1-gg)*(yy+3))==zz
 assert dd*(yy+3)>3*cc*(1-yy) and aa*(yy+3)>3*bb*(1-yy)
 for o in ORDERS:
  v=ds([[f[i][j] for j in o] for i in o])
  assert (min(v)>=0)==(o==(0,1,2,3,4));orderchecks+=1
 profiles.append((yy,gg*xx+(1-gg)*zz,ss,tt))

stability=0
for a,b in zip(profiles,profiles[173:]+profiles[:173]):
 yy,ww,ss,tt=a;yp,wp,sp,tp=b;e=max(abs(ss-sp),abs(tt-tp))
 assert abs(yy-yp)<=e/2 and abs(ww-wp)<=e/2;stability+=1

# Exact CLI radical inversion; includes irrational recovered parameters from rational F.
radical_cases=0
for a,b,c,d in product((s.Rational(1,4),s.Rational(1,2),s.Rational(3,4)),repeat=4):
 q=chart(a,b,c,d,s.Integer(0));p=ordered_inverse(q)
 if p is not None:
  assert all(s.simplify(v)==0 for v in quartet_matrix(*p)-q);radical_cases+=1

fixture=forward((Q(2,5),Q(1,3),Q(2,3),Q(3,4)))
root=Path(__file__).resolve().parents[1]
(root/'examples/five_cycle.json').write_text(json.dumps({'F':[[str(v) for v in row] for row in fixture]},indent=2)+'\n')
relabel=0
for o in ORDERS:
 q=s.Matrix([[s.Rational(str(fixture[i][j])) for j in o] for i in o])
 ans=recover(q);assert len(ans)==1;relabel+=1
(root/'checks/order_certificates.json').write_text(json.dumps(cert,indent=2)+'\n')
print(json.dumps({'symbolic_CF_bridge':True,'rational_parameter_roundtrips':len(profiles),
 'order_checks':orderchecks,'stability_comparisons':stability,'radical_image_cases':radical_cases,
 'full_relabelled_recoveries':relabel,'wrong_order_certificates':len(cert)},indent=2))
