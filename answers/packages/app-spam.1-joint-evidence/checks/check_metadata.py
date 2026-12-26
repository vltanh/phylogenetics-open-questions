#!/usr/bin/env python3
"""Check offline metadata and statement coverage."""
from pathlib import Path
import json
import re
import yaml
ROOT=Path(__file__).resolve().parents[1]
ns='SpacedBayes'
toolchain=(ROOT/'lean/lean-toolchain').read_text().strip()
assert toolchain=='leanprover/lean4:v4.37.0-rc1'
manifest=json.loads((ROOT/'lean/lake-manifest.json').read_text())
mathlib=next(p for p in manifest['packages'] if p['name']=='mathlib')
assert mathlib['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
metadata=yaml.safe_load((ROOT/'lean/palomar/SpacedBayes/formalization.yaml').read_text())
for key in ('project','sources','automation','review'):
    assert key in metadata
for key in ('name','authors','license'):
    assert metadata['project'][key]
assert metadata['automation']['methods'] and metadata['review']['status']
config=json.loads((ROOT/'lean/palomar/SpacedBayes/comparator.json').read_text())
targets=config['theorem_names']
assert targets and len(targets)==len(set(targets))
assert set(x['lean'] for x in metadata['alignment']['statements'])==set(targets)
assert metadata['status']['sorry_count']==0
assert (ROOT/'lean/palomar/SpacedBayes/Challenge.lean').read_text().count('  sorry\n')==len(targets)
assert len(re.findall(r'^theorem\s+', (ROOT/'lean/SpacedBayes/Main.lean').read_text(),re.M))==len(targets)
print(json.dumps({'status':'passed','shape':'v0.4 required fields, offline check',
                  'official_schema_validation':'not performed',
                  'independent_targets':len(targets)},indent=2))
