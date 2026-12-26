#!/usr/bin/env python3
"""Source/metadata integrity checks; this does not elaborate Lean."""
from pathlib import Path
import json, re, subprocess, sys
import yaml, jsonschema
ROOT=Path(__file__).resolve().parents[1]
subprocess.run([sys.executable,str(ROOT/'lean/scripts/sync_challenge.py'),'--check'],check=True)
proofs=list((ROOT/'lean/UnconditionalPD').glob('*.lean'))+[ROOT/'lean/palomar/UnconditionalPD/Solution.lean']
for path in proofs:
 text=path.read_text()
 text=re.sub(r'/\-.*?\-/','',text,flags=re.S)
 text=re.sub(r'--[^\n]*','',text)
 assert not re.search(r'\b(sorry|admit|axiom|sorryAx)\b',text),path
config=json.loads((ROOT/'lean/palomar/UnconditionalPD/comparator.json').read_text())
assert len(config['theorem_names'])==len(set(config['theorem_names']))==17
challenge=(ROOT/'lean/palomar/UnconditionalPD/Challenge.lean').read_text()
assert challenge.startswith('import Mathlib\n')
assert not re.search(r'^import UnconditionalPD',challenge,re.M)
assert len(re.findall(r'^  sorry$',challenge,re.M))==17
definitions=(ROOT/'lean/UnconditionalPD/Defs.lean').read_text()
shared=definitions.split('-- BEGIN SHARED DEFINITIONS\n')[1].split('-- END SHARED DEFINITIONS')[0]
definition_names=re.findall(r'^(?:noncomputable )?def ([A-Za-z_][A-Za-z_0-9]*)\b',shared,re.M)
assert len(definition_names)==len(set(definition_names))==19
assert config['definition_names'] == []
assert re.findall(r'^(?:noncomputable )?def ([A-Za-z_][A-Za-z_0-9]*)\b', challenge, re.M) == definition_names
assert 'namespace UnconditionalPD\nopen Finset\n' in challenge
assert challenge.split('-- BEGIN SHARED DEFINITIONS\n')[1].split('-- END SHARED DEFINITIONS')[0]==shared
meta=yaml.safe_load((ROOT/'lean/palomar/UnconditionalPD/formalization.yaml').read_text())
jsonschema.validate(meta,json.loads((ROOT/'checks/formalization.schema.json').read_text()))
assert len(meta['alignment']['statements'])==17
manifest=json.loads((ROOT/'lean/lake-manifest.json').read_text())
mathlib=[p for p in manifest['packages'] if p['name']=='mathlib'][0]
assert mathlib['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
assert (ROOT/'lean/lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
audit=(ROOT/'lean/scripts/Audit.lean').read_text()
for p in (ROOT/'lean/UnconditionalPD').glob('*.lean'):
 assert f'import all UnconditionalPD.{p.stem}\n' in audit
for target in config['theorem_names']:
 assert target in audit
print('Proof sources, target signatures, fixed definitions, metadata and dependencies passed the static checks.')
