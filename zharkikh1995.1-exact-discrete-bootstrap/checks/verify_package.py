#!/usr/bin/env python3
"""Static consistency checks; this does not invoke Lean or verify proofs."""
from pathlib import Path
import json,re
import yaml,jsonschema
root=Path(__file__).resolve().parents[1]
p=root/'lean/palomar/DiscreteBootstrap'
challenge=(p/'Challenge.lean').read_text()
solution=(p/'Solution.lean').read_text()
definitions=(root/'lean/DiscreteBootstrap/Defs.lean').read_text()
def block(t):
    a=t.index('-- BEGIN SHARED DEFINITIONS')
    b=t.index('-- END SHARED DEFINITIONS')+len('-- END SHARED DEFINITIONS')
    return t[a:b]
assert block(challenge)==block(definitions)
assert re.findall(r'^import (.+)$',challenge,re.M)==['Mathlib']
config=json.loads((p/'comparator.json').read_text())
targets=json.loads((p/'TARGETS.json').read_text())
assert config['theorem_names']==['DiscreteBootstrapChallenge.'+x['name'] for x in targets]
assert len(re.findall(r'\bsorry\b',challenge))==len(targets)
def header(text,name):
    m=re.search(r'(?m)^theorem '+name+r'\b[\s\S]*? := by',text)
    assert m,name
    return m.group(0)
for target in targets:
    name=target['name']
    lib=(root/'lean/DiscreteBootstrap'/target['file']).read_text()
    assert header(challenge,name)==header(solution,name)==header(lib,name),name
proofs=list((root/'lean/DiscreteBootstrap').glob('*.lean'))+[p/'Solution.lean']
for path in proofs:
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',path.read_text()),path
meta=yaml.safe_load((p/'formalization.yaml').read_text())
schema=json.loads((root/'checks/formalization.schema.json').read_text())
jsonschema.validate(meta,schema)
assert meta['version']=='v0.4'
assert meta['status']['sorry_count']==0
assert 'not compiled' in meta['project']['description']
assert (root/'lean/lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
manifest=json.loads((root/'lean/lake-manifest.json').read_text())
assert next(x for x in manifest['packages'] if x['name']=='mathlib')['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
report={'status':'static checks passed; Lean not executed','challenge_targets':len(targets),'shared_definitions_identical':True,'theorem_headers_identical':True,'proof_source_admissions':0,'metadata_schema':'v0.4','compiled':False,'kernel_verified':False,'comparator_executed':False}
(root/'checks/package-verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
