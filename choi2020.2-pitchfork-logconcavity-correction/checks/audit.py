#!/usr/bin/env python3
"""Static source, metadata, and dependency audit; this does not invoke Lean."""
from pathlib import Path
import json,re,subprocess,hashlib
import yaml,jsonschema

root=Path(__file__).resolve().parents[1]
subprocess.run(['python3',str(root/'lean/scripts/sync_palomar.py'),'--check'],check=True)
sources=list((root/'lean/PitchforkCorrection').glob('*.lean'))+[root/'lean/palomar/PitchforkCorrection/Solution.lean']
for f in sources:
    text=f.read_text()
    assert not re.search(r'\b(sorry|admit|native_decide)\b',text),f
    assert not re.search(r'^\s*(axiom|unsafe|opaque)\b',text,re.M),f
schema=json.loads((root/'checks/formalization-v0.4.schema.json').read_text())
meta=yaml.safe_load((root/'lean/palomar/PitchforkCorrection/formalization.yaml').read_text())
jsonschema.validate(meta,schema)
manifest=json.loads((root/'lean/lake-manifest.json').read_text())
mathlib=next(p for p in manifest['packages'] if p['name']=='mathlib')
assert mathlib['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
assert (root/'lean/lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
targets=json.loads((root/'lean/palomar/PitchforkCorrection/comparator.json').read_text())['theorem_names']
challenge=(root/'lean/palomar/PitchforkCorrection/Challenge.lean').read_text()
assert len(re.findall(r'\bsorry\b',challenge))==len(targets)
result=dict(static_audit='PASS',targets=len(targets),challenge_holes=len(targets),
 solution_holes=0,custom_axiom_declarations=0,metadata_schema='official v0.4',
 schema_sha256=hashlib.sha256((root/'checks/formalization-v0.4.schema.json').read_bytes()).hexdigest(),
 lean_compiled=False,comparator_executed=False,nanoda_executed=False,kernel_axiom_audit=False,
 note='Source synchronization and syntax-pattern audit are not an elaboration or kernel proof check.')
(root/'checks/source_audit.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
