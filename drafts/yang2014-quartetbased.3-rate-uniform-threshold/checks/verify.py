#!/usr/bin/env python3
"""Independent exact finite-state checks; not a substitute for general proofs."""
from fractions import Fraction as F
from itertools import product
from calculator import jc_law, summarize, equal_formulas, report
import json

counts={'literal_site_laws':0,'polynomial_separation_cases':0,'mixtures':0,'stability_cases':0}
for x,y in product([F(0),F(1,10),F(1,3),F(1,2),F(3,4),F(1)],repeat=2):
    law=jc_law([x]*4,y)
    assert sum(law.values())==1 and min(law.values())>=0
    q,pend,mean,candidates=summarize(law)
    p,f,d=equal_formulas(x,y)
    assert q==[p,f,f] and pend==[d]*4 and mean==d
    assert p-f==3*x*x*(1+x*x)*(1-y)/8
    for cand in candidates:
        assert sorted(cand)==sorted([d,d,d+3*x*x*(1-x*x)*(1-y)/8])
    counts['literal_site_laws']+=1
for iz in range(1,31):
    z=F(iz,31); x=z**3
    for iy in range(31):
        y=z*F(iy,30)
        p,f,d=equal_formulas(x,y)
        assert f<d/3<p
        assert 16*(equal_formulas(x,z)[0]-equal_formulas(x,z)[2]/3)==z**6*(1-z)**2*(5+6*z+7*z*z+8*z**3+z**4+2*z**4*(1-z))
        assert 16*(equal_formulas(x,z)[2]/3-equal_formulas(x,z)[1])==z**6*(1-z**3)*(4*z**4+z**3-2*z+1)
        counts['polynomial_separation_cases']+=1
for j in range(1,8):
    z1,z2=F(j,8),F(8-j,8)
    law1=jc_law([z1**3]*4,z1/2)
    law2=jc_law([z2**3]*4,z2)
    a=F(j,8)
    law={k:a*law1[k]+(1-a)*law2[k] for k in law1}
    q,pend,d,_=summarize(law)
    p1,f1,d1=equal_formulas(z1**3,z1/2);p2,f2,d2=equal_formulas(z2**3,z2)
    assert q==[a*p1+(1-a)*p2,a*f1+(1-a)*f2,a*f1+(1-a)*f2]
    assert pend==[a*d1+(1-a)*d2]*4
    assert q[1]<d/3<q[0]
    counts['mixtures']+=1
law=jc_law([F(1,10),F(9,10),F(1,10),F(9,10)],F(1,2))
q,pend,d,_=summarize(law)
assert q==[F(27501,640000),F(54129,640000),F(15729,640000)]
assert d==F(79191,640000)
witness_d=d
assert F(1,2)**12<F(1,10)*F(9,10)*F(1,10)*F(9,10)
assert not any(v['split']=='01|23' for v in report(law)['single_split_intervals'])
for z in [F(1,4),F(1,2),F(3,4)]:
    p,f,d=equal_formulas(z**3,z)
    delta=min(d/3-f,p-d/3); eps=delta/2
    for ep,ef,ed in product([-eps,0,eps],[-eps,0,eps],[-2*eps,0,2*eps]):
        assert f+ef<(d+ed)/3<p+ep
        counts['stability_cases']+=1
print(json.dumps({'status':'PASS',**counts,'asymmetric_witness':{'p':str(q[0]),'f':str(q[1]),'d':str(witness_d)}},indent=2))
