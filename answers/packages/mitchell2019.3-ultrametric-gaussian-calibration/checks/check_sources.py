#!/usr/bin/env python3
"""Literal source correspondence checks; deliberately does not invoke Lean."""
from pathlib import Path
import re
import json

p=Path(__file__).resolve().parents[1]
main=(p/'lean/UltrametricGaussian/Main.lean').read_text()
defs=(p/'lean/UltrametricGaussian/Defs.lean').read_text()
challenge=(p/'lean/palomar/UltrametricGaussian/Challenge.lean').read_text()
solution=(p/'lean/palomar/UltrametricGaussian/Solution.lean').read_text()
config=json.loads((p/'lean/palomar/UltrametricGaussian/comparator.json').read_text())

def signatures(text):
    return {m.group(1):' '.join(m.group(0).split()) for m in
            re.finditer(r'^theorem ([A-Za-z0-9_]+)[\s\S]*?(?=:= by)',text,re.M)}

assert signatures(main)==signatures(challenge)==signatures(solution)
assert challenge.startswith(defs)
assert config['definition_names'] == []
fixed = re.findall(r'^(?:noncomputable )?def (\w+)\b', defs, re.M)
assert fixed and len(fixed) == len(set(fixed))
assert re.findall(r'^(?:noncomputable )?def (\w+)\b', challenge, re.M) == fixed
assert not re.search(r'^import UltrametricGaussian\.',challenge,re.M)
expected=main.replace('namespace UltrametricGaussian\n',
                      'open UltrametricGaussian\nnamespace UltrametricGaussianChallenge\n',1)
expected=expected.replace('\nend UltrametricGaussian\n','\nend UltrametricGaussianChallenge\n')
assert solution==expected, 'Solution proof replay has diverged from Main'
for name,source in [('Main',main),('Defs',defs),('Solution',solution)]:
    clean=re.sub(r'/-[\s\S]*?-/','',source)
    clean=re.sub(r'--[^\n]*','',clean)
    assert not re.search(r'\b(sorry|admit|axiom)\b',clean),name
names=list(signatures(main))
assert config['theorem_names']==['UltrametricGaussianChallenge.'+n for n in names]
assert len(re.findall(r'^  sorry$',challenge,re.M))==len(names)
assert config['permitted_axioms']==['propext','Quot.sound','Classical.choice']
assert config['enable_nanoda'] is True
print(json.dumps({'matched_targets':len(names),'independent_copied_definitions':len(fixed),
                  'library_and_solution_holes':0},indent=2))
