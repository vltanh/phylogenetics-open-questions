#!/usr/bin/env python3
"""Source/package verification only. Never invokes Lean."""
import json,re,subprocess,sys
from pathlib import Path
import yaml,jsonschema
root=Path(__file__).resolve().parents[1]
subprocess.run([sys.executable,str(root/'lean/scripts/sync_targets.py'),'--check'],check=True,capture_output=True,text=True)
for path in (root/'lean/PlanarFan').glob('*.lean'):
 text=path.read_text()
 assert not re.search(r'\b(sorry|admit|axiom)\b',text),path
text=(root/'lean/palomar/PlanarFan/Solution.lean').read_text()
assert not re.search(r'\b(sorry|admit|axiom)\b',text)
challenge=(root/'lean/palomar/PlanarFan/Challenge.lean').read_text()
assert challenge.splitlines()[0]=='import Mathlib'
assert len(re.findall(r'^  sorry$',challenge,re.M))==18
cfg=json.loads((root/'lean/palomar/PlanarFan/comparator.json').read_text())
assert len(cfg['theorem_names'])==18 and cfg['enable_nanoda'] is True
schema=json.loads((root/'checks/formalization-v0.4.schema.json').read_text())
metadata=yaml.safe_load((root/'lean/palomar/PlanarFan/formalization.yaml').read_text())
jsonschema.validate(metadata,schema)
manifest=json.loads((root/'lean/lake-manifest.json').read_text())
pkg=next(p for p in manifest['packages'] if p['name']=='mathlib')
assert pkg['rev']==pkg['inputRev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
assert pkg['rev'] in (root/'lean/lakefile.toml').read_text()
assert (root/'lean/lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
print(json.dumps({'status':'passed','targets':18,'definition_and_signature_sync':True,
                  'source_admission_scan':'clean outside deliberate Challenge holes',
                  'metadata_schema':'official v0.4','pins':'consistent',
                  'Lean_elaboration_compilation_kernel':'not run'},indent=2))
