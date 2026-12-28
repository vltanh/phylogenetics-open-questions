#!/usr/bin/env python3
"""Regenerate or byte-check independent Challenge definitions and matching target headers."""
from pathlib import Path
import argparse
import json
import re

ROOT=Path(__file__).resolve().parents[1]
targets=json.loads((ROOT/'scripts/targets.json').read_text())
sources='\n'.join(p.read_text() for p in sorted((ROOT/'ScaleDesign').glob('*.lean')))
definitions=(ROOT/'ScaleDesign/Defs.lean').read_text().removeprefix('import Mathlib\n\nnoncomputable section\n')
headers={}
inline_proofs=set()
for target in targets:
    name=target['name']
    match=re.search(r'^theorem '+re.escape(name)+r'\b([\s\S]*?) := by\b( ring)?',sources,re.M)
    if not match:
        raise AssertionError(f'Missing theorem header: {name}')
    headers[name]='theorem '+name+match.group(1)
    if match.group(2):
        inline_proofs.add(name)

challenge='import Mathlib\n\nnoncomputable section\n\n-- BEGIN SHARED DEFINITIONS\n'+definitions+'-- END SHARED DEFINITIONS\n\n'
challenge+='namespace ScaleDesignChallenge\nopen ScaleDesign Set\n\n'
solution='import ScaleDesign.Main\n\nnamespace ScaleDesignChallenge\nopen ScaleDesign Set\n\n'
for target in targets:
    name=target['name'];header=headers[name]
    if name in inline_proofs:
        challenge+=header+' := by ring\n\n'
        solution+=header+' := by ring\n\n'
        continue
    challenge+=header+' := by\n  sorry\n\n'
    solution+=header+' := by\n  exact ScaleDesign.'+name+' '+target['args']+'\n\n'
challenge+='end ScaleDesignChallenge\n'
solution+='end ScaleDesignChallenge\n'
comparator={'challenge_module':'ScaleDesign.Challenge','solution_module':'ScaleDesign.Solution',
            'theorem_names':['ScaleDesignChallenge.'+t['name'] for t in targets],
            'definition_names':[],'permitted_axioms':['propext','Quot.sound','Classical.choice'],
            'enable_nanoda':True}
audit='import ScaleDesign.Main\n\n'+'\n'.join('#print axioms ScaleDesign.'+t['name'] for t in targets)+'\n'
outputs={'palomar/ScaleDesign/Challenge.lean':challenge,'palomar/ScaleDesign/Solution.lean':solution,
         'palomar/ScaleDesign/comparator.json':json.dumps(comparator,indent=2)+'\n','scripts/Audit.lean':audit}
parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--check',action='store_true')
args=parser.parse_args()
for name,contents in outputs.items():
    path=ROOT/name
    if args.check:
        assert path.read_text()==contents,f'Out of sync: {name}'
    else:
        path.write_text(contents)
print(f'{len(targets)} independent target signatures and copied definitions match' if args.check
      else f'Generated {len(targets)} independent targets')
