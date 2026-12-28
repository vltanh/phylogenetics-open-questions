#!/usr/bin/env python3
from pathlib import Path
import json,re,subprocess,sys
import yaml,jsonschema
ROOT=Path(__file__).resolve().parents[1]
subprocess.run([sys.executable,str(ROOT/'lean/scripts/sync_palomar.py'),'--check'],check=True)
files=list((ROOT/'lean/EqualEdgeFitch').glob('*.lean'))+[ROOT/'lean/palomar/EqualEdgeFitch/Solution.lean']
for p in files:
    s=p.read_text()
    assert not re.search(r'\b(sorry|admit|native_decide)\b',s),p
    assert not re.search(r'^\s*(axiom|unsafe)\b',s,re.M),p
meta=yaml.safe_load((ROOT/'lean/palomar/EqualEdgeFitch/formalization.yaml').read_text())
schema=json.loads((ROOT/'checks/formalization-v0.4.schema.json').read_text())
jsonschema.validate(meta,schema)
assert (ROOT/'lean/lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
manifest=json.loads((ROOT/'lean/lake-manifest.json').read_text())
assert any(x['name']=='mathlib' and x.get('inputRev')=='v4.37.0-rc1' for x in manifest['packages'])
config=json.loads((ROOT/'lean/palomar/EqualEdgeFitch/comparator.json').read_text())
targets=config['theorem_names']
assert targets and len(targets)==len(set(targets))
assert sorted(entry['lean'] for entry in meta['alignment']['statements'])==sorted(targets)
result={'source_admission_scan':'passed','independent_targets':len(targets),
        'metadata_schema':'v0.4 valid','dependency_pins':'passed'}
print(json.dumps(result,indent=2))
(ROOT/'checks/source-review-results.json').write_text(json.dumps(result,indent=2)+'\n')
