#!/usr/bin/env python3
"""Static source/signature/metadata audit. This does NOT elaborate or compile Lean."""
from pathlib import Path
import json,re,sys
import yaml,jsonschema
ROOT=Path(__file__).resolve().parents[1]

def strip_comments(s):
    out=[];i=0;depth=0
    while i<len(s):
        if s.startswith('/-',i):depth+=1;i+=2
        elif depth and s.startswith('-/',i):depth-=1;i+=2
        elif depth:i+=1
        elif s.startswith('--',i):
            j=s.find('\n',i);i=len(s) if j<0 else j
        else:out.append(s[i]);i+=1
    assert depth==0,'unclosed Lean block comment'
    return ''.join(out)

def signatures(s):
    return {m.group(1):re.sub(r'\s+',' ',m.group(0).removesuffix(' := by')).strip()
      for m in re.finditer(r'(?m)^theorem\s+(\w+)\b[\s\S]*? := by',strip_comments(s))}

def main():
    targets=json.loads((ROOT/'checks/targets.json').read_text())
    modules={'FastMulRFS.'+p.stem for p in (ROOT/'lean/FastMulRFS').glob('*.lean')} | {'FastMulRFS.Solution'}
    imports=re.findall(r'^import all (\S+)$',(ROOT/'lean/scripts/Audit.lean').read_text(),re.M)
    assert len(imports)==len(modules) and set(imports)==modules, 'Every library module and Solution needs explicit import all'
    names=[t['name'] for t in targets]
    folder=ROOT/'lean/palomar/FastMulRFS'
    ch=signatures((folder/'Challenge.lean').read_text())
    sol=signatures((folder/'Solution.lean').read_text())
    lib=signatures('\n'.join(p.read_text() for p in sorted((ROOT/'lean/FastMulRFS').glob('*.lean'))))
    assert set(ch)==set(sol)==set(names)
    for n in names:assert ch[n]==sol[n]==lib[n],f'signature differs: {n}'
    allfiles=list((ROOT/'lean').rglob('*.lean'))
    proof_files=[p for p in allfiles if p.name!='Challenge.lean']
    for p in proof_files:
        code=strip_comments(p.read_text())
        assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',code),p
    challenge_code=strip_comments((folder/'Challenge.lean').read_text())
    assert len(re.findall(r'\bsorry\b',challenge_code))==len(names)
    assert re.findall(r'^(?:public )?import (.*)$',challenge_code,re.M)==['FastMulRFS.CounterexampleDefs']
    defs=strip_comments((ROOT/'lean/FastMulRFS/Defs.lean').read_text())
    assert not re.search(r'^(?:public )?import FastMulRFS\.',defs,re.M)
    assert not re.search(r'\btheorem\b',defs),'Defs unexpectedly exports research theorem'
    extra=strip_comments((ROOT/'lean/FastMulRFS/CounterexampleDefs.lean').read_text())
    assert re.findall(r'^(?:public )?import (.*)$',extra,re.M)==['FastMulRFS.Defs']
    assert not re.search(r'\btheorem\b',extra),'CounterexampleDefs unexpectedly exports research theorem'
    config=json.loads((folder/'comparator.json').read_text())
    assert config['theorem_names']==['FastMulRFSChallenge.'+n for n in names]
    assert set(config['permitted_axioms'])=={'propext','Quot.sound','Classical.choice'}
    meta=yaml.safe_load((folder/'formalization.yaml').read_text())
    schema=json.loads((ROOT/'checks/formalization-v0.4.schema.json').read_text())
    jsonschema.validate(meta,schema)
    assert {s['lean'] for s in meta['alignment']['statements']}==set(config['theorem_names'])
    assert meta['status']['sorry_count']==0
    assert 'partial' in meta['status']['scope'].lower()
    assert (ROOT/'lean/lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
    report={'status':'pass','proof_modules':len(list((ROOT/'lean/FastMulRFS').glob('*.lean'))),
      'library_theorems':sum(len(re.findall(r'(?m)^theorem\s+\w+',strip_comments(p.read_text()))) for p in (ROOT/'lean/FastMulRFS').glob('*.lean')),'exact_matching_targets':len(names),
      'intentional_challenge_holes':len(names),'proof_admissions':0,
      'metadata_schema':'official v0.4','static_audit_only':True,
      'verification_evidence':'checks/build-repair-verification.json'}
    print(json.dumps(report,indent=2))

if __name__=='__main__':main()
