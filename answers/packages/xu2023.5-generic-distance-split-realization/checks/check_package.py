#!/usr/bin/env python3
"""Static submission checks. These do not claim Lean kernel verification."""
from pathlib import Path
import re,json
p=Path(__file__).resolve().parents[1]
lib=(p/'lean/DistanceSplit/Defs.lean').read_text()
c=(p/'lean/palomar/DistanceSplit/Challenge.lean').read_text()
s=(p/'lean/palomar/DistanceSplit/Solution.lean').read_text()
assert c.startswith(lib), 'Challenge definition copy drifted'
head=lambda x: {m.group(1):re.sub(r'\s+',' ',m.group(0).rsplit(':= by',1)[0]).strip() for m in re.finditer(r'theorem\s+(\w+)[\s\S]*?:= by',x)}
ch=head(c[len(lib):]); sh=head(s)
assert ch==sh, 'Challenge and Solution statement headers differ'
mh=head((p/'lean/DistanceSplit/Main.lean').read_text())
assert ch==mh, 'Challenge and Main statement headers differ'
config=json.loads((p/'lean/palomar/DistanceSplit/comparator.json').read_text())
assert config['theorem_names']==['DistanceSplitChallenge.'+n for n in ch]
meta=(p/'lean/palomar/DistanceSplit/formalization.yaml').read_text()
assert re.findall(r'lean: "([^"]+)"',meta)==config['theorem_names']
for f in (p/'lean').rglob('*.lean'):
    if f.name=='Challenge.lean': continue
    body=f.read_text()
    assert not re.search(r'\bsorry\b|\badmit\b|^\s*axiom\s',body,re.M), f
assert c[len(lib):].count('  sorry')==len(ch)
print(json.dumps({'status':'passed','targets':len(ch),'definition_copy':'identical','statement_headers':'Main/Challenge/Solution identical','metadata_targets':'aligned','proof_holes_outside_challenge':0,'kernel_verification':'not run'},indent=2))
