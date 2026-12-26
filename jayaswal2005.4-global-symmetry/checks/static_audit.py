#!/usr/bin/env python3
"""Static interface/source/schema checks, deliberately not a Lean verifier."""
from pathlib import Path
import json,re,yaml,jsonschema,hashlib
ROOT=Path(__file__).resolve().parents[1]
T=json.loads((ROOT/'checks/targets.json').read_text())
defs=(ROOT/'lean/GlobalSymmetry/Defs.lean').read_text()
challenge=(ROOT/'lean/palomar/GlobalSymmetry/Challenge.lean').read_text()
solution=(ROOT/'lean/palomar/GlobalSymmetry/Solution.lean').read_text()
assert challenge.split('\n-- END CANONICAL DEFINITIONS\n')[0]==defs
assert 'import GlobalSymmetry' not in challenge

def header(s,n):
    m=re.search(r'(?m)^theorem '+re.escape(n)+r'\b[\s\S]*? := by',s)
    assert m,n
    return m.group()
for t in T:
    lib=(ROOT/f"lean/GlobalSymmetry/{t['module']}.lean").read_text()
    assert header(lib,t['name'])==header(challenge,t['name'])==header(solution,t['name'])
    assert f"exact GlobalSymmetry.{t['name']}" in solution

def remove_comments(text):
    text=re.sub(r'/\-[\s\S]*?\-/','',text)
    return re.sub(r'--[^\n]*','',text)
for f in (ROOT/'lean/GlobalSymmetry').glob('*.lean'):
    code=remove_comments(f.read_text())
    assert not re.search(r'\b(sorry|admit)\b',code),f
    assert not re.search(r'^\s*(axiom|constant)\s',code,re.M),f
assert not re.search(r'\b(sorry|admit)\b',remove_comments(solution))
assert len(re.findall(r'\bsorry\b',remove_comments(challenge)))==len(T)
config=json.loads((ROOT/'lean/palomar/GlobalSymmetry/comparator.json').read_text())
assert config['theorem_names']==['GlobalSymmetryChallenge.'+x['name'] for x in T]
assert config['enable_nanoda'] is True
schema=json.loads((ROOT/'lean/palomar/GlobalSymmetry/formalization.schema.json').read_text())
metadata=yaml.safe_load((ROOT/'lean/palomar/GlobalSymmetry/formalization.yaml').read_text())
jsonschema.validate(metadata,schema)
manifest=json.loads((ROOT/'lean/lake-manifest.json').read_text())
assert next(p['rev'] for p in manifest['packages'] if p['name']=='mathlib')=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
assert (ROOT/'lean/lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
print(json.dumps({'targets':len(T),'canonical_definitions':'exact byte match','headers':'exact match',
 'proof_source_holes':0,'metadata_schema':'valid v0.4','lean_compilation':'not run'},indent=2))
