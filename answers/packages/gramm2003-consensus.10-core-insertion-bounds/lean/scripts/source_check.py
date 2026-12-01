#!/usr/bin/env python3
from pathlib import Path
import json,re
root=Path(__file__).resolve().parents[1]
records=json.loads((root/'scripts/target-records.json').read_text())
challenge=(root/'palomar/CoreBounds/Challenge.lean').read_text()
solution=(root/'palomar/CoreBounds/Solution.lean').read_text()
for r in records:
    h='theorem '+r['name']+r['header']+' :='
    assert h in challenge and h in solution, r['name']
assert not re.search(r'import\s+CoreBounds',challenge)
for p in root.rglob('*.lean'):
    if '.lake' in p.parts:continue
    s=p.read_text()
    assert s.lstrip().startswith('module'),p
    if p.name!='Challenge.lean':
        assert not re.search(r'\b(sorry|admit)\b',s),p
        assert not re.search(r'(?m)^\s*(axiom|unsafe|opaque)\b',s),p
    for block in re.findall(r'-- BEGIN (?:SHARED|REALIZATION) DEFINITIONS\n([\s\S]*?)-- END (?:SHARED|REALIZATION) DEFINITIONS',s):
        assert block in challenge,p
config=json.loads((root/'palomar/CoreBounds/comparator.json').read_text())
assert len(config['theorem_names'])==len(records)
assert set(config['theorem_names'])=={'CoreBoundsChallenge.'+r['name'] for r in records}
print(json.dumps({'targets':len(records),'status':'static source checks passed; no elaboration'},indent=2))
