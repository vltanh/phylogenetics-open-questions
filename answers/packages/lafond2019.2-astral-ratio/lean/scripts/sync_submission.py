#!/usr/bin/env python3
"""Synchronize/check independent Palomar target signatures and wrapper proofs.

This is a static source check, not Lean elaboration or kernel verification.
"""
from pathlib import Path
import importlib.util
import json
import sys
sys.dont_write_bytecode = True

ROOT=Path(__file__).resolve().parent.parent
spec=importlib.util.spec_from_file_location('sync_defs',ROOT/'scripts/sync_challenge_defs.py')
mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
TARGETS=[
 ('Coverage','quartet_support_coverage','S hS'),
 ('Coverage','fourSet_embedding_injective',''),
 ('Main','actualCost_distance_sum','hk t'),
 ('Main','central_instance_optimal','hk'),
 ('Main','restricted_instance_optimum','hk i₀ h₀'),
 ('Main','central_instance_unique','hk t ht heq'),
 ('Main','restricted_instance_unique','hk i₀ h₀ t ht heq'),
 ('Score','medoid_bound','d k hk p center hself hsymm htriangle'),
 ('Main','two_input_median','d s t center hself hsymm htriangle'),
 ('Main','two_input_positive_example',''),
 ('Main','fixed_k_sharpness','k hk ε hε'),
 ('Quantitative','sharp_finite_gap','k t hk ht'),
 ('Main','quadratic_actual_ratio','k hk'),
]
BEGIN='-- BEGIN TARGETS\n';END='-- END TARGETS\n'

def targets(solution=False):
    out=[]
    for module,name,args in TARGETS:
        decl=mod.declaration(module,name)
        if ' := by' not in decl: raise ValueError(f'{module}.{name}: expected tactic proof')
        head=decl.split(' := by',1)[0]
        proof=('exact AstralRatio.'+name+(' '+args if args else '')) if solution else 'sorry'
        out.append(head+' := by\n  '+proof+'\n')
    return '\n'.join(out)

def expected_solution():
    return '''module

public import AstralRatio.Main

/-! Proofs of the independent Challenge targets. This file never imports the
    Challenge; the signatures and copied definitions are checked separately. -/

@[expose] public section

namespace AstralRatioChallenge

open AstralHierarchy AstralRatio
variable {k H m : ℕ}

'''+targets(True)+'\nend AstralRatioChallenge\n'

def comparator():
    return {'challenge_module':'AstralRatio.Challenge','solution_module':'AstralRatio.Solution',
      'theorem_names':['AstralRatioChallenge.'+n for _,n,_ in TARGETS],
      'definition_names':[], 'permitted_axioms':['propext','Quot.sound','Classical.choice'],
      'enable_nanoda':True}

def main():
    check='--check' in sys.argv[1:]
    if any(a!='--check' for a in sys.argv[1:]): raise SystemExit('usage: sync_submission.py [--check]')
    chal=ROOT/'palomar/AstralRatio/Challenge.lean'
    text=chal.read_text();i=text.index(BEGIN)+len(BEGIN);j=text.index(END)
    desired=text[:i]+targets(False)+'\n'+text[j:]
    files={chal:desired, ROOT/'palomar/AstralRatio/Solution.lean':expected_solution(),
      ROOT/'palomar/AstralRatio/comparator.json':json.dumps(comparator(),indent=2)+'\n'}
    if check:
        bad=[str(p.relative_to(ROOT)) for p,t in files.items() if not p.exists() or p.read_text()!=t]
        if bad: raise SystemExit('FAIL: stale source interfaces: '+', '.join(bad))
        print(f'PASS: {len(TARGETS)} independent target signatures and Solution wrappers match source')
    else:
        for p,t in files.items(): p.write_text(t)
        print(f'Updated {len(TARGETS)} independent Palomar targets')

if __name__=='__main__': main()
