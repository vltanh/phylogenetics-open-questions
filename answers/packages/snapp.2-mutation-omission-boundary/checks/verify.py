#!/usr/bin/env python3
"""Independent exact finite-pattern checks; no floating-point calculations."""
from fractions import Fraction as F
from itertools import product, combinations
from pathlib import Path
import json, re

ROOT=Path(__file__).resolve().parents[1]

def beta_spin_moment(r,k):
    if k % 2: return F(0)
    a=(1-r)/(2*r)
    # E[(2X-1)^(2m)] = product_(j=0)^(m-1) (2j+1)/(2a+2j+1).
    ans=F(1)
    for j in range(k//2): ans*=F(2*j+1)/(2*a+2*j+1)
    return ans

def star_pattern(r,c,spins):
    # Expand the conditional independent Bernoulli law directly, rather
    # than using the singleton/doubleton formulas of the manuscript.
    ans=F(0)
    for bits in product((0,1),repeat=len(spins)):
        inds=[i for i,b in enumerate(bits) if b]
        sign=1
        for i in inds: sign*=spins[i]
        ans+=sign*c**len(inds)*beta_spin_moment(r,len(inds))
    return ans/F(2**len(spins))

def formulas(r,t):
    q=t*r; u=3*t*t*r*r/(1+2*r)
    return (1+6*q+u)/16,(1-u)/16,(1-2*q+u)/16

def neutral_ratio(s): return (1+s)/(1+3*s)
def obstruction(r,t): return (1+2*r)*(1-4*t*r)+9*t*t*r*r

checks=0
# Direct moment integration and every marginal, across rational parameters.
for r,c in product([F(i,12) for i in range(1,12)],repeat=2):
    t=c*c
    p={s:star_pattern(r,c,s) for s in product((-1,1),repeat=4)}
    assert sum(p.values())==1 and min(p.values())>0
    p0,p1,p2=formulas(r,t)
    for s,prob in p.items():
        k=s.count(1)
        assert prob==([p0,p1,p2,p1,p0][k])
    for k in range(1,4):
        for subset in combinations(range(4),k):
            marg={a:sum(prob for s,prob in p.items() if tuple(s[i] for i in subset)==a)
                  for a in product((-1,1),repeat=k)}
            # Pair-matched no-mutation root variance is t*r.
            for a,prob in marg.items(): assert prob==star_pattern(t*r,F(1),a)
    assert star_pattern(t*r,F(1),(1,1,1,1))>p[(1,1,1,1)]
    assert 2*p2-p1==obstruction(r,t)/(16*(1+2*r))
    assert 9*obstruction(r,t)==(9*r*t-2*(1+2*r))**2+(1+2*r)*(5-8*r)
    R=p2/p1
    if obstruction(r,t)>0:
        s=(1-R)/(3*R-1)
        assert 0<s<1 and neutral_ratio(s)==R
        n0,n1,n2=formulas(s,F(1))
        assert n1/(8*n1+6*n2)==p1/(8*p1+6*p2)
        assert n2/(8*n1+6*n2)==p2/(8*p1+6*p2)
    else: assert R<=F(1,2)
    checks+=1
# Sharp cutoff and explicit minimizers.
for r in [F(i,80) for i in range(1,80)]:
    t=2*(1+2*r)/(9*r)
    assert obstruction(r,t)==(1+2*r)*(5-8*r)/9
    if r>F(5,8): assert 0<t<1 and obstruction(r,t)<0
    checks+=1
# Exact witness uses t, not c, rational.
_,p1,p2=formulas(F(3,4),F(3,4))
assert (p1,p2,p1-2*p2)==(F(397,10240),F(163,10240),F(71,10240))
# Neutral quartet inequality and pair-matched fourth gap.
for r,t in product([F(i,20) for i in range(1,20)],repeat=2):
    _,n1,n2=formulas(r,F(1))
    assert 2*n2-n1==(1-r)**2/(16*(1+2*r))>=0
    u=3*t*t*r*r/(1+2*r); un=3*t*t*r*r/(1+2*t*r)
    assert un-u==6*t*t*r**3*(1-t)/((1+2*t*r)*(1+2*r))>0
    checks+=1
# Formal source review checks and exact standalone synchronization.
defs=(ROOT/'lean/SnappBoundary/Defs.lean').read_text()
main=(ROOT/'lean/SnappBoundary/Main.lean').read_text()
solution=(ROOT/'lean/palomar/SnappBoundary/Solution.lean').read_text()
challenge=(ROOT/'lean/palomar/SnappBoundary/Challenge.lean').read_text()
assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',main)
assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',solution)
assert solution==defs.replace('SnappBoundary','SnappBoundaryChallenge')+'\n'+main.split('namespace SnappBoundary\n',1)[1].rsplit('end SnappBoundary',1)[0].join(['namespace SnappBoundaryChallenge\n','end SnappBoundaryChallenge\n'])
names=re.findall(r'^theorem (\w+)',main,re.M)
assert names==re.findall(r'^theorem (\w+)',challenge,re.M)
assert names==re.findall(r'^theorem (\w+)',solution,re.M)
def signatures(text):
    return {m.group(1): text[m.start():text.index(":= by",m.start())].strip()
            for m in re.finditer(r"^theorem (\w+)",text,re.M)}
assert signatures(main)==signatures(challenge)==signatures(solution)
assert challenge.startswith(defs.replace("SnappBoundary","SnappBoundaryChallenge"))
conf=json.loads((ROOT/'lean/palomar/SnappBoundary/comparator.json').read_text())
assert conf['theorem_names']==['SnappBoundaryChallenge.'+n for n in names]
print(json.dumps({'exact_parameter_checks':checks,'theorem_targets':len(names),
                  'all_pattern_and_marginal_checks':'passed','source_sync':'passed',
                  'kernel_evidence':'checks/build-repair-verification.json (separate executed audit)' },indent=2))
