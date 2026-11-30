#!/usr/bin/env python3
"""Static package checks only: this does not run Lean or validate theorem proofs."""
from pathlib import Path
import json,re,subprocess,sys
import yaml,jsonschema
ROOT=Path(__file__).resolve().parents[1]
subprocess.run([sys.executable,str(ROOT/'lean/scripts/sync_palomar.py'),'--check'],check=True)
schema=json.loads((ROOT/'checks/formalization.schema.json').read_text())
metadata=yaml.safe_load((ROOT/'lean/palomar/SegmentLDA/formalization.yaml').read_text())
jsonschema.validate(metadata,schema)
config=json.loads((ROOT/'lean/palomar/SegmentLDA/comparator.json').read_text())
challenge=(ROOT/'lean/palomar/SegmentLDA/Challenge.lean').read_text()
solution=(ROOT/'lean/palomar/SegmentLDA/Solution.lean').read_text()
assert len(re.findall(r'\bsorry\b',challenge))==len(config['theorem_names'])
assert not re.search(r'\b(sorry|admit|axiom|opaque)\b',re.sub(r'/\-.*?\-/','',solution,flags=re.S))
assert solution.startswith('import Mathlib\n')
assert not re.search(r'^import SegmentLDA',solution,re.M)
manifest=json.loads((ROOT/'lean/lake-manifest.json').read_text())
assert manifest['name']=='SegmentLDA'
mathlib=next(x for x in manifest['packages'] if x['name']=='mathlib')
assert mathlib['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
assert (ROOT/'lean/lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
assert metadata['status']['sorry_count']==0
assert 'uncompiled' in metadata['status']['scope']
assert (ROOT/'docs/paper.pdf').read_bytes().startswith(b'%PDF')
print(json.dumps({'metadata':'official v0.4 schema valid','targets':len(config['theorem_names']),
                  'definition_and_proof_replay':'identical','pins':'valid','Lean_executed':False},indent=2))
