#!/usr/bin/env python3
"""Source audit only: exact target headers and theorem-free definition closure."""
from pathlib import Path
import hashlib,json,re
R=Path(__file__).resolve().parents[1]
P=R/'palomar/StrictSupernetwork'
C=(P/'Challenge.lean').read_text();S=(P/'Solution.lean').read_text()
def targets(text):
    return {m.group(1):' '.join(m.group(0).removesuffix(' := by').split())
            for m in re.finditer(r'^theorem\s+(\w+)\b[\s\S]*? := by',text,re.M)}
c,s=targets(C),targets(S)
assert c==s,(c.keys(),s.keys())
config=json.loads((P/'comparator.json').read_text())
assert config['theorem_names']==['StrictSupernetworkChallenge.'+x for x in c]
D=(R/'StrictSupernetwork/Defs.lean').read_text()
assert re.findall(r'^import\s+(.+)$',D,re.M)==['Mathlib']
assert re.findall(r'^import\s+(.+)$',C,re.M)==['StrictSupernetwork.Defs']
assert not re.search(r'^\s*(?:theorem|lemma|axiom)\s+',D,re.M)
for f in [R/'StrictSupernetwork/Defs.lean',R/'StrictSupernetwork/Main.lean',P/'Solution.lean']:
    # Strip comments before detecting forbidden proof holes and added axioms.
    t=re.sub(r'/\-[\s\S]*?\-/','',f.read_text());t=re.sub(r'--[^\n]*','',t)
    assert not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',t),f
assert len(re.findall(r'^\s+sorry\s*$',C,re.M))==len(c)
manifest={'verification':'source-only; compilation and comparator not run',
          'targets':len(c),'definition_sha256':hashlib.sha256(D.encode()).hexdigest(),
          'matching_statement_headers':True,'proved_source_placeholders':0}
print(json.dumps(manifest,indent=2))
