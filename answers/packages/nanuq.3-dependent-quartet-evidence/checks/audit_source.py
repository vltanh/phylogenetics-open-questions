#!/usr/bin/env python3
"""Static statement/definition/admission audit. Does not invoke Lean."""
import json
from pathlib import Path
import re
root = Path(__file__).resolve().parents[1]
lean = root/'lean'
config = json.loads((lean/'palomar/QuartetEvidence/comparator.json').read_text())
texts = {n:(lean/n).read_text() for n in [
    'QuartetEvidence/Defs.lean', 'QuartetEvidence/Main.lean',
    'palomar/QuartetEvidence/Challenge.lean', 'palomar/QuartetEvidence/Solution.lean']}
def shared(s):
    return s.split('-- BEGIN SHARED DEFINITIONS\n',1)[1].split('-- END SHARED DEFINITIONS',1)[0]
assert shared(texts['QuartetEvidence/Defs.lean']) == shared(texts['palomar/QuartetEvidence/Challenge.lean'])
def headers(s):
    return {m.group(1):s[m.start():s.index(':= by',m.start())].strip()
            for m in re.finditer(r'^theorem (\w+)',s,re.M)}
h = [headers(texts[k]) for k in ['QuartetEvidence/Main.lean',
       'palomar/QuartetEvidence/Challenge.lean','palomar/QuartetEvidence/Solution.lean']]
assert h[0] == h[1] == h[2]
assert config['theorem_names'] == ['QuartetEvidenceChallenge.'+n for n in h[0]]
for name, s in texts.items():
    if 'Challenge.lean' not in name:
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',s), name
assert len(re.findall(r'\bsorry\b', texts['palomar/QuartetEvidence/Challenge.lean'])) == len(h[0])
print(json.dumps({'matching_targets': len(h[0]), 'identical_definitions': True,
                  'proof_admissions': 0, 'lean_executed': False}, indent=2))
