#!/usr/bin/env python3
"""Static correspondence check; deliberately does not run Lean."""
from pathlib import Path
import re,json,sys
from package_sources import ROOT,DEST,MODULES,TARGETS,expected,signatures
challenge,solution=expected()
assert (DEST/'Challenge.lean').read_text()==challenge,'Challenge differs from generated definitions/signatures'
assert (DEST/'Solution.lean').read_text()==solution,'Solution differs from complete proof-source replay'
assert challenge.count('  sorry\n')==len(TARGETS)
for path in [ROOT/'SymmetricMean'/f'{m}.lean' for m in MODULES]+[DEST/'Solution.lean']:
 text=path.read_text()
 text=re.sub(r'/\-[\s\S]*?\-/','',text)
 text=re.sub(r'--[^\n]*','',text)
 assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',text),path
comp=json.loads((DEST/'comparator.json').read_text())
assert comp['theorem_names']==['SymmetricMeanChallenge.'+x for x in TARGETS]
assert set(re.findall(r'^import (.+)$',challenge,re.M))=={'Mathlib'}
import yaml,jsonschema
jsonschema.validate(yaml.safe_load((DEST/'formalization.yaml').read_text()),json.loads((ROOT.parent/'checks'/'formalization.schema.json').read_text()))
print(json.dumps({'metadata_schema':'v0.4 valid','targets':len(TARGETS),'copied_definitions':'exact','target_signatures':'exact',
 'solution_replay':'exact','proof_holes':0,'custom_axioms':0,
 'Lean_compilation':'not run','kernel_check':'not run'},indent=2))
