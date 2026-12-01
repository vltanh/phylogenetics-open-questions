#!/usr/bin/env python3
"""Generate independent copied definitions and exact Challenge interfaces.

No target proof is copied into Challenge. Use --check for a read-only comparison.
This script neither invokes Lean nor claims kernel verification.
"""
from pathlib import Path
import argparse
import json
import re

ROOT=Path(__file__).resolve().parents[1]


def generate():
    targets=json.loads((ROOT/'scripts/targets.json').read_text())
    defs=(ROOT/'FalseBridge/Defs.lean').read_text()
    assert defs.startswith('import Mathlib\n')
    defs=defs.removeprefix('import Mathlib\n')
    assert not re.search(r'^\s*(?:theorem|lemma)\b',defs,re.M)
    prefix='\nnamespace FalseBridgeChallenge\n\nopen FalseBridge\nopen scoped BigOperators\n\n'
    challenge=['import Mathlib\n\n/-! Independent Challenge: literal model definitions only;\n',
               'target proofs are intentionally open. -/\n',
               '-- BEGIN SHARED DEFINITIONS\n',defs,'\n-- END SHARED DEFINITIONS\n',prefix]
    solution=['import FalseBridge.Main\n\n/-! Matching complete proof draft. Not compiled. -/\n',prefix]
    for t in targets:
        src=(ROOT/f"FalseBridge/{t['module']}.lean").read_text()
        match=re.search(r'^theorem '+re.escape(t['name'])+r'\b([\s\S]*?) :=',src,re.M)
        assert match,t
        header=match.group(0).removesuffix(' :=')
        note=f"/-- {t['source']}. -/\n"
        challenge.extend([note,header,' := by\n  sorry\n\n'])
        solution.extend([note,header,' := by\n  apply FalseBridge.'+t['name']+' <;> assumption\n\n'])
    challenge.append('end FalseBridgeChallenge\n')
    solution.append('end FalseBridgeChallenge\n')
    comparator={'challenge_module':'FalseBridge.Challenge','solution_module':'FalseBridge.Solution',
                'theorem_names':['FalseBridgeChallenge.'+t['name'] for t in targets],
                'definition_names':[], 'permitted_axioms':['propext','Quot.sound','Classical.choice'],
                'enable_nanoda':True}
    audit='import FalseBridge.Main\n\n'+'\n'.join('#print axioms FalseBridge.'+t['name'] for t in targets)+'\n'
    return {ROOT/'palomar/FalseBridge/Challenge.lean':''.join(challenge),
            ROOT/'palomar/FalseBridge/Solution.lean':''.join(solution),
            ROOT/'palomar/FalseBridge/comparator.json':json.dumps(comparator,indent=2)+'\n',
            ROOT/'scripts/Audit.lean':audit}


def main():
    p=argparse.ArgumentParser();p.add_argument('--check',action='store_true');a=p.parse_args()
    for path,content in generate().items():
        if a.check:
            assert path.read_text()==content,f'stale generated file: {path}'
        else:
            path.parent.mkdir(parents=True,exist_ok=True);path.write_text(content)
    targets=json.loads((ROOT/'scripts/targets.json').read_text())
    print(json.dumps({'independent_targets':len(targets),'mode':'check' if a.check else 'write',
                      'Lean_compilation':'not performed'}))


if __name__=='__main__':main()
