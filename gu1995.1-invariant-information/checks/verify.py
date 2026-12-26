#!/usr/bin/env python3
"""Exact symbolic and static checks. Does not run Lean or certify its kernel."""
from pathlib import Path
import hashlib, itertools, json, re
import sympy as S
import mpmath as mp
import yaml, jsonschema

ROOT=Path(__file__).resolve().parents[1]
L=ROOT/'lean'; P=L/'palomar/InvariantInfo'
checks=[]
def ok(name): checks.append({'check':name,'status':'pass'})
def strip_comments(text):
    text=re.sub(r'/\-.*?\-/','',text,flags=re.S)
    return re.sub(r'--[^\n]*','',text)
def theorem_statements(text):
    result={}
    for m in re.finditer(r'^theorem\s+(\w+)\b',text,re.M):
        end=text.index(':=',m.end())
        result[m.group(1)]=re.sub(r'\s+',' ',text[m.start():end]).strip()
    return result

canonical=(L/'InvariantInfo/Defs.lean').read_text()
challenge=(P/'Challenge.lean').read_text(); solution=(P/'Solution.lean').read_text()
start=challenge.index('import Mathlib'); end=challenge.index('\nopen Filter InvariantInfo',start)
assert canonical.strip()==challenge[start:end].strip()
assert re.findall(r'^import\s+(.+)$',challenge,re.M)==['Mathlib']
ok('independent Mathlib-only Challenge and literal canonical definitions')
cs=theorem_statements(challenge);ss=theorem_statements(solution)
assert cs==ss
config=json.loads((P/'comparator.json').read_text())
assert sorted(config['theorem_names'])==sorted('InvariantInfoChallenge.'+n for n in cs)
assert config['enable_nanoda'] is True
assert set(config['permitted_axioms'])=={'propext','Quot.sound','Classical.choice'}
assert sorted(config['definition_names'])==sorted('InvariantInfo.'+n for n in re.findall(r'^(?:noncomputable )?def (\w+)',canonical,re.M))
ok(f'identical explicit Challenge/Solution statements for {len(cs)} targets and strict comparator configuration')
for file in [*sorted((L/'InvariantInfo').glob('*.lean')),P/'Solution.lean']:
    clean=strip_comments(file.read_text())
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',clean), file
assert len(re.findall(r'\bsorry\b',strip_comments(challenge)))==len(cs)
ok('no proof holes or custom axioms in candidate development; intentional holes confined to Challenge')
meta=yaml.safe_load((P/'formalization.yaml').read_text()); schema=json.loads((P/'formalization-v0.4.schema.json').read_text())
jsonschema.validate(meta,schema)
assert hashlib.sha256((P/'formalization-v0.4.schema.json').read_bytes()).hexdigest()=='69377af4b43a5eadc5525b43567b2ebf78f03864edb77d9b05ed10a9e497201c'
assert all(item['status']=='source-reviewed; not compiled' for item in meta['alignment']['statements'])
ok('official v0.4 metadata schema and honest source-review status')
manifest=json.loads((L/'lake-manifest.json').read_text())
mathlib=[p for p in manifest['packages'] if p['name']=='mathlib'][0]
assert mathlib['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
assert (L/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
ok('reference-layout toolchain and exact Mathlib pin')

# Derive JC class probabilities independently from the root transition sum.
u,v,z=S.symbols('u v z'); R=S.Rational
B=[(1+3*u*v+3*u*z+3*v*z+6*u*v*z)/16,
 R(3,16)*(1+3*u*v-u*z-v*z-2*u*v*z),
 R(3,16)*(1+3*u*z-u*v-v*z-2*u*v*z),
 R(3,16)*(1+3*v*z-u*v-u*z-2*u*v*z),
 R(3,8)*(1-u*v-u*z-v*z+2*u*v*z)]
def cls(a,b,c):
    if a==b:return 0 if b==c else 1
    if a==c:return 2
    if b==c:return 3
    return 4
mult=[0]*5
for a,b,c in itertools.product(range(4),repeat=3):
    cat=cls(a,b,c);mult[cat]+=1
    raw=sum(R(1,4)*((1+3*u)/4 if r==a else (1-u)/4)*((1+3*v)/4 if r==b else (1-v)/4)*((1+3*z)/4 if r==c else (1-z)/4) for r in range(4))
    assert S.expand(raw-B[cat]/[4,12,12,12,24][cat])==0
assert mult==[4,12,12,12,24]
assert S.expand(sum(B)-1)==0
ok('all 64 full labeled JC probabilities and equality-class multiplicities from independent root sum')

w,k,h,A=S.symbols('w k h A');H=k*A-h**2
Iww=k**2/(1-w*k)+k/w
Iwa=w*k*h/(1-w*k)+h
Iaa=w*A+w**2*h**2/(1-w*k)
assert S.factor(Iww*Iaa-Iwa**2-H/(1-w*k))==0
assert S.factor(Iww-Iwa**2/Iaa-H/(w*(A-w*H)))==0
ok('exact Fisher determinant and Schur-complement rational identities')

M=S.Matrix([[R(-9,16),R(3,16),R(3,16),R(6,16)],[R(3,16),R(-9,16),R(3,16),R(6,16)],[R(3,16),R(3,16),R(-9,16),R(6,16)],[R(3,8),R(3,8),R(3,8),R(-3,4)]])
ells=S.Matrix(S.symbols('l1 l2 l3 lT'));a=M*S.ones(4,1);b=M*ells;K=sum(a)
assert list(a)==[R(3,16),R(3,16),R(3,16),R(3,8)] and K==R(15,16)
mean=sum(ells[:3])/3
C=3*sum((e-mean)**2 for e in ells[:3])+R(18,5)*(ells[3]-mean)**2
assert S.expand(sum(bi**2/ai for ai,bi in zip(a,b))-sum(b)**2/K-C)==0
ok('exact JC leading coefficients and weighted-variance constant')

alpha,s=S.symbols('alpha s',positive=True)
F=1-S.exp(-alpha*S.log(1+s/alpha))
der=S.exp(-alpha*S.log(1+s/alpha))*(S.log(1+s/alpha)-s/(s+alpha))
assert S.simplify(S.diff(F,alpha)-der)==0
ok('actual gamma-deficit derivative independently differentiated')

# Small, reproducible high-precision sanity check, not an asymptotic proof.
mp.mp.dps=250
numeric=[]
for lengths in [(mp.mpf(1),)*3,tuple(map(mp.mpf,['0.2','0.7','1.3']))]:
    x,y,z=lengths;ds=[x+y,x+z,y+z,x+y+z]
    logs=list(map(mp.log,ds));lm=sum(logs[:3])/3
    c=3*sum((l-lm)**2 for l in logs[:3])+mp.mpf(18)/5*(logs[3]-lm)**2
    previous=None
    for t in [100,200]:
        al=mp.exp(-t);ww=mp.mpf('0.7')
        ff=[-mp.expm1(-al*mp.log1p(si/al)) for si in ds]
        dd=[mp.exp(-al*mp.log1p(si/al))*(mp.log1p(si/al)-si/(si+al)) for si in ds]
        q=[sum(mp.mpf(str(M[i,j]))*ff[j] for j in range(4)) for i in range(4)]
        d=[sum(mp.mpf(str(M[i,j]))*dd[j] for j in range(4)) for i in range(4)]
        kk=sum(q);aa=sum(di**2/qi for qi,di in zip(q,d))
        hh=sum((q[i]*d[j]-q[j]*d[i])**2/(q[i]*q[j]) for i in range(4) for j in range(i+1,4))
        eff=hh/(ww*(aa-ww*hh));known=kk/(ww*(1-ww*kk))
        rel=abs((t**3/al)*eff/(c/ww)-1)
        assert rel<mp.mpf('0.1')
        if previous is not None: assert rel<previous
        previous=rel
        numeric.append({'lengths':[str(v) for v in lengths],'t':t,'scaled_eff_relative_error':mp.nstr(rel,10),'scaled_known':mp.nstr(known/(al*t),12),'scaled_efficiency_ratio':mp.nstr(t**4*eff/known,12)})
ok('four high-precision sanity evaluations for equal and unequal lengths; no statistical theorem inferred')
report={'question':'gu1995.1','result_status':'Partial / Claimed','checks':checks,'independent_targets':len(cs),'definition_targets':len(config['definition_names']),'lean_compilation':'not run','kernel_audit':'not run','palomar_comparator':'not run','human_review':'none claimed','numeric_sanity':numeric}
(ROOT/'checks/report.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':'pass','checks':len(checks),'independent_targets':len(cs),'lean_compilation':'not run'},indent=2))
