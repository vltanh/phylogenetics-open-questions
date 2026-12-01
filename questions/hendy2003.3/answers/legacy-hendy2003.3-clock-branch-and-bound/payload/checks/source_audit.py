#!/usr/bin/env python3
"""Source/target hygiene and correspondence; no elaboration claim."""
from pathlib import Path
import json
import re

root=Path(__file__).resolve().parents[1]
lib=root/'lean/ClockSearch'
pal=root/'lean/palomar/ClockSearch'
targets=json.loads((root/'docs/targets.json').read_text())
challenge=(pal/'Challenge.lean').read_text()
solution=(pal/'Solution.lean').read_text()
def shared(text):
    return text.split('-- BEGIN SHARED DEFINITIONS\n',1)[1].split('-- END SHARED DEFINITIONS',1)[0]
assert shared(challenge)==shared((lib/'Defs.lean').read_text())
assert re.findall(r'^import (.*)$',challenge,re.M)==['Mathlib']
assert re.findall(r'^import (.*)$',solution,re.M)==['ClockSearch.Main']
def headers(text):
    return {m.group(1):m.group(0).removesuffix(' := by')
            for m in re.finditer(r'^theorem (\w+)\b[\s\S]*? := by',text,re.M)}
ch=headers(challenge);so=headers(solution)
for target in targets:
    name=target['name']
    actual=headers((lib/(target['module']+'.lean')).read_text())[name]
    assert actual==target['header']==ch[name]==so[name],name
assert set(ch)==set(so)=={t['name'] for t in targets}
def without_comments(text):
    return re.sub(r'--[^\n]*','',re.sub(r'/-[\s\S]*?-/','',text))
for path in list(lib.glob('*.lean'))+list((root/'lean/CherryBounds').glob('*.lean'))+[pal/'Solution.lean',root/'lean/scripts/FullAudit.lean']:
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',without_comments(path.read_text())),path
assert len(re.findall(r'\bsorry\b',without_comments(challenge)))==len(targets)
config=json.loads((pal/'comparator.json').read_text())
assert config['theorem_names']==['ClockSearchChallenge.'+t['name'] for t in targets]
assert config['permitted_axioms']==['propext','Quot.sound','Classical.choice']
assert config['enable_nanoda'] is True
manifest=json.loads((root/'lean/lake-manifest.json').read_text())
assert next(p for p in manifest['packages'] if p['name']=='mathlib')['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
metadata=json.loads((pal/'formalization.yaml').read_text())
assert len(metadata['alignment']['statements'])==len(targets)
assert {s['lean'] for s in metadata['alignment']['statements']}==set(config['theorem_names'])
print(json.dumps({'status':'passed','matching_targets':len(targets),
                  'implementation_and_solution_proof_holes':0,'compiles_Lean_in_this_check':False,
                  'recorded_verification':json.loads((root/'checks/verification.json').read_text())},indent=2))
