#!/usr/bin/env python3
"""Generate, or check, exact standalone Challenge/Solution source copies."""
from pathlib import Path
import argparse
import re
import json

ROOT=Path(__file__).resolve().parents[1]
MODULES=['Defs','Laws','Gradient','Moments','Comparison']
TARGETS=['rootY_law','unrootY_law','rootP_law','unrootP_law','advance_mean',
 'rootP_mean','unrootP_mean','pda_mean_gap','gradient_identity','exact_distance',
 'yule_upper_bound','mean_gap_le_width_tv','pda_lower_bound',
 'bounds_strictly_separated','cherry_tv_comparison','yule_strictly_below_pda',
 'yule_epsilon_bound','yule_distance_tends_to_zero']


def body(name):
    source=(ROOT/'CherryTV'/f'{name}.lean').read_text()
    return source.split('namespace CherryTV\n',1)[1].rsplit('\nend CherryTV',1)[0].strip()


def expected():
    bodies=[body(name) for name in MODULES]
    whole='\n\n'.join(bodies)
    headers=[]
    for name in TARGETS:
        match=re.search(r'^theorem '+re.escape(name)+r'\b',whole,re.M)
        if not match:raise ValueError(name)
        end=whole.index(':=',match.start())
        headers.append(whole[match.start():end].rstrip())
    prefix='import Mathlib\n\nnoncomputable section\n\nnamespace CherryTVChallenge\n\n'
    suffix='\n\nend CherryTVChallenge\n'
    challenge=prefix+bodies[0]+'\n\n'+'\n\n'.join(h+' := by\n  sorry' for h in headers)+suffix
    solution=prefix+whole+suffix
    config=dict(challenge_module='CherryTV.Challenge',solution_module='CherryTV.Solution',
                theorem_names=['CherryTVChallenge.'+n for n in TARGETS],definition_names=[],
                permitted_axioms=['propext','Quot.sound','Classical.choice'],enable_nanoda=True)
    audit='import CherryTV.Comparison\nimport CherryTV.Solution\n\n'+'\n'.join('#print axioms CherryTV.'+n for n in TARGETS)+'\n'
    audit += '\nopen Lean Elab Command'+'\n\nelab "#auditCherryTV" : command => do\n  let env ← getEnv\n  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]\n  let mut count : Nat := 0\n  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do\n    if (`CherryTV).isPrefixOf moduleName && moduleName != `CherryTV.Challenge then\n      for declaration in data.constNames do\n        count := count + 1\n        let dependencies ← liftCoreM <| collectAxioms declaration\n        unless dependencies.all (allowed.contains ·) do\n          throwError m!"Unexpected dependencies in {declaration}: {dependencies}"\n  logInfo m!"Audited {count} declarations; only the permitted standard dependencies occur."\n\n#auditCherryTV\n'
    return {'palomar/CherryTV/Challenge.lean':challenge,'palomar/CherryTV/Solution.lean':solution,
            'palomar/CherryTV/comparator.json':json.dumps(config,indent=2)+'\n',
            'scripts/Audit.lean':audit}


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    for path,content in expected().items():
        dest=ROOT/path
        if args.check:
            assert dest.read_text()==content,path+' differs from canonical sources'
        else:
            dest.parent.mkdir(parents=True,exist_ok=True)
            dest.write_text(content)
    print(('Checked' if args.check else 'Generated')+f' {len(TARGETS)} standalone theorem targets and all definitions.')
