#!/usr/bin/env python3
"""Synchronize independent Palomar definitions and exactly matching target statements.
No Lean build, theorem checking, or definition equivalence is implied by this script.
"""
from pathlib import Path
import json,re
ROOT=Path(__file__).resolve().parents[2]
LEAN=ROOT/'lean'
TARGETS=json.loads((ROOT/'checks/targets.json').read_text())
def signature(module,name):
    source=(LEAN/'NJConeCounts'/f'{module}.lean').read_text()
    match=re.search(r'(?m)^theorem '+re.escape(name)+r'\b',source)
    assert match,name
    end=source.index(':=',match.start())
    return source[match.start():end].rstrip()
def outputs():
    definitions=(LEAN/'NJConeCounts/Defs.lean').read_text()
    challenge='import Mathlib\n\n-- BEGIN SHARED DEFINITIONS\n'+definitions.split('import Mathlib\n',1)[1].lstrip()+'-- END SHARED DEFINITIONS\n\nnamespace NJConeCountsChallenge\nopen NJConeCounts\n\n'
    solution='import NJConeCounts.Main\n\nnamespace NJConeCountsChallenge\nopen NJConeCounts\n\n'
    for target in TARGETS:
        sig=signature(target['module'],target['name'])
        start='section\n'+target['context']+'\n/-- '+target['paper']+'. -/\n'+sig+' := by\n'
        challenge+=start+'  sorry\nend\n\n'
        solution+=start+'  exact NJConeCounts.'+target['name']+' '+target['arguments']+'\nend\n\n'
    challenge+='end NJConeCountsChallenge\n'
    solution+='end NJConeCountsChallenge\n'
    comparator={'challenge_module':'NJConeCounts.Challenge','solution_module':'NJConeCounts.Solution','theorem_names':['NJConeCountsChallenge.'+t['name'] for t in TARGETS],'definition_names':[],'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
    return {'Challenge.lean':challenge,'Solution.lean':solution,'comparator.json':json.dumps(comparator,indent=2)+'\n'}
if __name__=='__main__':
    for name,text in outputs().items():(LEAN/'palomar/NJConeCounts'/name).write_text(text)
    print(f'Synchronized {len(TARGETS)} independent Challenge/Solution targets.')
