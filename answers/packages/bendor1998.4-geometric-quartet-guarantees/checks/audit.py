#!/usr/bin/env python3
"""Static source, fidelity and metadata checks; actual kernel receipts are separate."""
from pathlib import Path
import hashlib,json,re,runpy
import yaml,jsonschema
ROOT=Path(__file__).resolve().parents[1]
LEAN=ROOT/'lean'
PAL=LEAN/'palomar/QuartetGeometry'
runpy.run_path(str(LEAN/'scripts/verify_sources.py'),run_name='__main__')
fidelity=json.loads((ROOT/'checks/signature-fidelity.json').read_text())
for relative,digest in fidelity['verified_lean_sha256'].items():
    assert hashlib.sha256((ROOT/relative).read_bytes()).hexdigest()==digest,relative
schema=ROOT/'checks/formalization-v0.4.schema.json'
metadata=yaml.safe_load((PAL/'formalization.yaml').read_text())
jsonschema.validate(metadata,json.loads(schema.read_text()))
assert 'Claimed' in metadata['status']['scope']
config=json.loads((PAL/'comparator.json').read_text())
both=json.loads((ROOT/'checks/integration-evidence/comparator-both.json').read_text())
base=dict(both);base.pop('external_kernels');base['enable_nanoda']=True
assert base==config
assert set(both['external_kernels'])=={'con-ron','nanoda'}
imports=set(re.findall(r'^import all (\S+)$',(LEAN/'scripts/Audit.lean').read_text(),re.M))
assert imports=={'QuartetGeometry.'+p.stem for p in (LEAN/'QuartetGeometry').glob('*.lean')}|{'QuartetGeometry.Solution'}
for p in LEAN.rglob('*.lean'):
    if '.lake' in p.parts:continue
    assert p.read_text().splitlines()[0]=='module',p
    assert len(p.read_text().splitlines())<10000,p
assert len((PAL/'Challenge.lean').read_text().splitlines())<1000
manifest=json.loads((LEAN/'lake-manifest.json').read_text())
assert next(x['rev'] for x in manifest['packages'] if x['name']=='mathlib')=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
assert (LEAN/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
result={'status':'passed','catalogue_scope':'Claimed unpublished fixed-method guarantee','exact_targets':14,'original_theorem_lemma_headers':42,'shared_definitions':'exact match','data_preservation':'only documented sum-binder parentheses repair, identical in Defs and Challenge','metadata_schema':'official v0.4','schema_sha256':hashlib.sha256(schema.read_bytes()).hexdigest(),'import_all_modules':len(imports),'invokes_lean':False,'actual_kernel_evidence':'checks/kernel-verification.json'}
(ROOT/'checks/source_audit.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
