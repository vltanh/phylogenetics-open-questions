#!/usr/bin/env python3
"""Static source and metadata checks; Lean evidence is recorded separately."""
from pathlib import Path
import hashlib,json,re
import yaml,jsonschema

ROOT=Path(__file__).resolve().parents[1]
LEAN=ROOT/'lean'
PAL=LEAN/'palomar/QuintetKernel'

def without_comments(text):
    out=[];i=depth=0
    while i<len(text):
        if text.startswith('/-',i):depth+=1;i+=2
        elif depth and text.startswith('-/',i):depth-=1;i+=2
        elif depth:
            if text[i]=='\n':out.append('\n')
            i+=1
        elif text.startswith('--',i):
            j=text.find('\n',i);i=len(text) if j<0 else j
        else:out.append(text[i]);i+=1
    assert depth==0
    return ''.join(out)

def header(text,name):
    m=re.search(r'^theorem '+re.escape(name)+r'\b[\s\S]*?\s*:=',text,re.M)
    assert m,name
    return m.group(0)

config=json.loads((PAL/'comparator.json').read_text())
challenge=(PAL/'Challenge.lean').read_text()
solution=(PAL/'Solution.lean').read_text()
canonical=(LEAN/'QuintetKernel/Main.lean').read_text()
normalize=lambda s: re.sub(r'\s+','',without_comments(s.split('\ntheorem local_distance',1)[0]))
assert normalize(canonical)==normalize(challenge)==normalize(solution)
assert canonical==solution
assert not re.search(r'^import QuintetKernel\.Challenge\b',solution,re.M)
for target in config['theorem_names']:
    name=target.rsplit('.',1)[1]
    assert header(challenge,name)==header(solution,name)==header(canonical,name),name
fidelity=json.loads((ROOT/'checks/signature-fidelity.json').read_text())
for relative,digest in fidelity['original_file_sha256'].items():
    assert hashlib.sha256((ROOT/relative).read_bytes()).hexdigest()==digest,relative
files=list((LEAN/'QuintetKernel').glob('*.lean'))+[PAL/'Solution.lean']
for p in files:
    clean=without_comments(p.read_text())
    assert not re.search(r'\b(sorry|admit|native_decide|implemented_by|unsafe)\b',clean),p
    assert not re.search(r'^\s*axiom\b',clean,re.M),p
holes=len(re.findall(r'\bsorry\b',without_comments(challenge)))
assert holes==len(config['theorem_names'])==7
schema_path=ROOT/'checks/formalization-v0.4.schema.json'
jsonschema.validate(yaml.safe_load((PAL/'formalization.yaml').read_text()),json.loads(schema_path.read_text()))
manifest=json.loads((LEAN/'lake-manifest.json').read_text())
assert next(p for p in manifest['packages'] if p['name']=='mathlib')['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
assert (LEAN/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
r=dict(status='passed',exact_targets=7,shared_definitions='identical',proof_admissions_or_custom_axioms=0,intentional_challenge_holes=holes,metadata_schema='official v0.4',schema_sha256=hashlib.sha256(schema_path.read_bytes()).hexdigest(),invokes_lean=False,actual_kernel_evidence='checks/kernel-verification.json')
(ROOT/'checks/source_audit.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r,indent=2))
