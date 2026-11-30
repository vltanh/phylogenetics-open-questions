#!/usr/bin/env python3
"""Exact literal-law and post-mixture checks for the paired-cherry extension."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
from calculator import jc_law,summarize,balanced_formulas

root=Path(__file__).resolve().parents[1]
cases=[]
for u,v in product([F(1,2),F(2,3)],repeat=2):
    for factor in [F(0),F(1,2),F(1)]:
        cases.append((u**6,v**6,u*v*factor))
# Strongly different cherries in both directions; exact candidate-switch ties.
cases.extend([(F(9,10)**6,F(1,2)**6,F(9,20)),
              (F(1,2)**6,F(9,10)**6,F(9,20)),
              (F(1,2),F(1,4),F(3,5)),(F(1,4),F(1,2),F(3,5))])
laws=[]
regimes=set()
for x,z,y in cases:
    law=jc_law([x,x,z,z],y)
    q,pd,mean,candidates=summarize(law)
    p,f,d,left,right=balanced_formulas(x,z,y)
    assert q==[p,f,f]
    assert pd==[min(left),min(left),min(right),min(right)]
    assert mean==d
    for i in range(4):
        c,ss=(left if i<2 else right)
        assert sorted(candidates[i])==sorted([c,c,ss])
        regimes.add('cross' if c<ss else 'same' if ss<c else 'tie')
    assert y**6<=x*z
    assert f<d/3<p
    laws.append(law)
assert regimes=={'cross','same','tie'}
# Mix laws whose minimizing left/right candidates need not agree.
mixtures=[[(12,F(1,2)),(13,F(1,2))],
          [(0,F(0)),(12,F(1,3)),(5,F(2,3))],
          [(14,F(1,2)),(15,F(1,2))]]
nonlinear=0
for mix in mixtures:
    law={site:sum((wt*laws[j][site] for j,wt in mix),F(0)) for site in laws[0]}
    q,pd,d,_=summarize(law)
    pc=fc=avg=cc=F(0);cx=sx=cz=sz=F(0)
    for j,wt in mix:
        p,f,dm,left,right=balanced_formulas(*cases[j])
        pc+=wt*p;fc+=wt*f;avg+=wt*dm
        cx+=wt*left[0];sx+=wt*left[1]
        cz+=wt*right[0];sz+=wt*right[1]
        cc+=wt*(left[0]+right[0])/2
    actual=(min(cx,sx)+min(cz,sz))/2
    assert q==[pc,fc,fc] and d==actual
    assert avg<=d<=cc and fc<d/3<pc
    nonlinear+=d!=avg
assert nonlinear>0
# Exact polynomial separation grid, including both orderings and y=0.
grid=0
for u,v in product([F(1,5),F(1,3),F(1,2),F(2,3),F(4,5)],repeat=2):
    for t in [F(0),F(1,7),F(1,2),F(1)]:
        p,f,d,_,_=balanced_formulas(u**6,v**6,u*v*t)
        assert f<d/3<p
        grid+=1
result={'literal_site_laws':len(cases),'candidate_regimes':sorted(regimes),
        'literal_mixtures':len(mixtures),'nonlinear_normalizer_mixtures':nonlinear,
        'exact_separation_grid':grid,'lean_compiled':False}
(root/'checks/balanced_results.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
