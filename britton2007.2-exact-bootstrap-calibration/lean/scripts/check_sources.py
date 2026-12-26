#!/usr/bin/env python3
"""Check copied definitions/signatures and draft hygiene, without compiling Lean."""
from pathlib import Path
import json,re

root=Path(__file__).resolve().parents[2]
lib=root/'lean/BootstrapCalibration'
targets=json.loads((root/'checks/targets.json').read_text())
def headers(text):
    return {m.group(1):m.group(0).split(' := by')[0]
            for m in re.finditer(r'theorem\s+(\w+)[\s\S]*? := by',text)}
alltext='\n'.join(p.read_text() for p in lib.glob('*.lean'))
canonical=headers(alltext)
challenge=(root/'lean/palomar/BootstrapCalibration/Challenge.lean').read_text()
solution=(root/'lean/palomar/BootstrapCalibration/Solution.lean').read_text()
for label,text in [('Challenge',challenge),('Solution',solution)]:
    actual=headers(text)
    assert set(actual)==set(targets),(label,set(actual)^set(targets))
    for name in targets:
        assert actual[name]==canonical[name],(label,name)
defs=(lib/'Defs.lean').read_text().replace('namespace BootstrapCalibration','namespace BootstrapCalibrationChallenge').replace('end BootstrapCalibration','end BootstrapCalibrationChallenge')
defs=defs.removesuffix('\nend\nend BootstrapCalibrationChallenge\n')
assert challenge.startswith(defs)
for p in list(lib.glob('*.lean'))+[root/'lean/palomar/BootstrapCalibration/Solution.lean']:
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',p.read_text()),p
assert len(re.findall(r'\bsorry\b',challenge))==len(targets)
config=json.loads((root/'lean/palomar/BootstrapCalibration/comparator.json').read_text())
assert config['permitted_axioms']==['propext','Quot.sound','Classical.choice']
assert config['enable_nanoda'] is True
manifest=json.loads((root/'lean/lake-manifest.json').read_text())
assert next(p for p in manifest['packages'] if p['name']=='mathlib')['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
print(json.dumps({'status':'passed','matching_targets':len(targets),'proof_holes':0,
                  'compilation_performed':False},indent=2))
