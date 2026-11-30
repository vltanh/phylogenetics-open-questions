#!/usr/bin/env python3
"""Static package checks only: this script never invokes Lean or Lake."""
from pathlib import Path
import json,re,subprocess,sys

root=Path(__file__).resolve().parent.parent
challenge=root/'palomar/YuleAnomaly/Challenge.lean'
solution=root/'palomar/YuleAnomaly/Solution.lean'
comp=json.loads((root/'palomar/YuleAnomaly/comparator.json').read_text())
ch=challenge.read_text();sol=solution.read_text()
assert re.findall(r'^import (.+)$',ch,re.M)==['Mathlib']
def header(text,name):
    m=re.search(r'theorem '+re.escape(name)+r'\b([\s\S]*?) := by',text)
    assert m,name
    return m.group(0)
for full in comp['theorem_names']:
    name=full.split('.')[-1]
    assert header(ch,name)==header(sol,name),name
    assert 'YuleAnomaly.'+name in sol,name
for p in list((root/'YuleAnomaly').glob('*.lean'))+[solution]:
    text=re.sub(r'/-[\s\S]*?-/', '',p.read_text())
    text=re.sub(r'--[^\n]*','',text)
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',text),p
assert len(re.findall(r'\bsorry\b',ch))==len(comp['theorem_names'])
manifest=json.loads((root/'lake-manifest.json').read_text())
assert manifest['name']=='YuleAnomaly'
mathlib=next(p for p in manifest['packages'] if p['name']=='mathlib')
assert mathlib['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
assert (root/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
subprocess.run([sys.executable,str(root/'scripts/sync_challenge_defs.py'),'--check'],check=True)
print(json.dumps({'status':'PASS','theorem_signatures':len(comp['theorem_names']),
                  'solution_placeholders':0,'challenge_independent':True,
                  'verification':'static source checks; Lean not compiled'},indent=2))
