#!/usr/bin/env python3
"""Source/schema checks only; deliberately does not compile or elaborate Lean."""
from pathlib import Path
import json
import re
import subprocess
import yaml
import jsonschema

ROOT=Path(__file__).resolve().parents[1]
subprocess.run(['python',str(ROOT/'lean/scripts/sync_targets.py'),'--check'],check=True)
bad=[]
for path in list((ROOT/'lean/ScaleDesign').glob('*.lean'))+[ROOT/'lean/palomar/ScaleDesign/Solution.lean']:
    text=path.read_text()
    # The source has no nested block comments; remove documentation before scanning.
    text=re.sub(r'/\-[\s\S]*?\-/','',text)
    text=re.sub(r'--[^\n]*','',text)
    if re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide)\b',text):
        bad.append(str(path.relative_to(ROOT)))
assert not bad,bad
challenge=(ROOT/'lean/palomar/ScaleDesign/Challenge.lean').read_text()
assert re.findall(r'^import (.*)$',challenge,re.M)==['Mathlib']
targets=json.loads((ROOT/'lean/scripts/targets.json').read_text())
# Each target is either an independent placeholder or a direct ring proof.
blocks = re.split(r'(?m)^theorem ',challenge)[1:]
assert [block.split()[0] for block in blocks] == [t['name'] for t in targets]
for block in blocks:
    body = block.split(' := by', 1)[1].split('end ScaleDesignChallenge')[0].strip()
    assert body in ('ring', 'sorry'), block.split()[0]
assert len(re.findall(r'\bsorry\b',challenge)) == sum(' := by\n  sorry' in b for b in blocks)
metadata=yaml.safe_load((ROOT/'lean/palomar/ScaleDesign/formalization.yaml').read_text())
schema=json.loads((ROOT/'checks/formalization.schema.json').read_text())
jsonschema.validate(metadata,schema)
receipt={'targets':len(targets),'definitions_byte_equal':True,'target_headers_byte_equal':True,
         'proof_admissions_found':False,'custom_axiom_declarations_found':False,
         'metadata_schema':'official formalization.yaml v0.4',
         'scope':'source correspondence and metadata'}
(ROOT/'checks/source-review.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2))
