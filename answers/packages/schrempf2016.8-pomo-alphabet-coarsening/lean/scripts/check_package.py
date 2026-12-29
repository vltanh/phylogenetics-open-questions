#!/usr/bin/env python3
"""Source-level packaging checks; this script does not elaborate Lean."""
from pathlib import Path
import re,json
root=Path(__file__).resolve().parents[1]
defs=(root/'PoMoCoarsening/Defs.lean').read_text()
challenge=(root/'palomar/PoMoCoarsening/Challenge.lean').read_text()
solution=(root/'palomar/PoMoCoarsening/Solution.lean').read_text()
shared=challenge.split('-- BEGIN SHARED DEFINITIONS\n',1)[1].split('\n-- END SHARED DEFINITIONS',1)[0]
assert shared == defs[defs.index('namespace PoMoCoarsening'):].strip()
for file in (root/'PoMoCoarsening').glob('*.lean'):
    text=file.read_text()
    assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b',re.sub(r'/\*.*?\*/','',text,flags=re.S)), file
assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b', solution)
def signatures(text):
    return [re.sub(r'\s+',' ',s).strip() for s in re.findall(r'theorem\s+(.*?)\s*:= by',text,re.S)]
assert signatures(challenge)==signatures(solution)
config=json.loads((root/'palomar/PoMoCoarsening/comparator.json').read_text())
assert len(config['theorem_names'])==len(signatures(challenge))==4
assert challenge.count('  sorry')==4
print('PASS: identical copied definitions; identical four Challenge/Solution statements; no proof holes outside Challenge')
print('SOURCE CHECK ONLY: Lean and comparator were not executed')
