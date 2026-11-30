#!/usr/bin/env python3
"""Static correspondence checks only; never invokes Lean or Comparator."""
from pathlib import Path
import json,re
p=Path(__file__).resolve().parents[1]
def shared(s):
    return s.split('-- BEGIN SHARED DEFINITIONS\n',1)[1].split('-- END SHARED DEFINITIONS',1)[0]
def headers(s):
    return dict(re.findall(r'^theorem (\w+)([\s\S]*?) := by\n',s,re.M))
defs=(p/'FirstShape/Defs.lean').read_text()
main=(p/'FirstShape/Main.lean').read_text()
challenge=(p/'palomar/FirstShape/Challenge.lean').read_text()
solution=(p/'palomar/FirstShape/Solution.lean').read_text()
assert shared(defs)==shared(challenge),'independent Challenge definitions differ'
a,b,c=headers(main),headers(challenge),headers(solution)
assert a==b==c,'theorem signatures differ'
for path in [p/'FirstShape/Defs.lean',p/'FirstShape/Main.lean',p/'palomar/FirstShape/Solution.lean']:
    text=path.read_text()
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',text),path
cfg=json.loads((p/'palomar/FirstShape/comparator.json').read_text())
assert cfg['theorem_names']==['FirstShapeChallenge.'+n for n in b]
assert challenge.count('  sorry\n')==len(b)
print(json.dumps({'status':'passed','targets':len(b),'definition_fidelity':'exact',
                 'statement_fidelity':'exact','proof_holes':0,'lean_compiled':False},indent=2))
