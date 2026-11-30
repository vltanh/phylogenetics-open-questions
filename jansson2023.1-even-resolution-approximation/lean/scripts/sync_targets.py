#!/usr/bin/env python3
"""Build/check independent Challenge and Solution from the canonical sources."""
from pathlib import Path
import argparse,json,re

ROOT=Path(__file__).resolve().parents[1]
MODULES=['Defs','Moments','Derandomize','Hierarchy']
TARGETS=['base_cyclic','base_moment','odd_moment','even_moment',
 'optimal_even_stochastic','optimal_even_moment','even_strict_improvement',
 'two_node_ratio','potential_update_average','coordinate_step','weighted_completion',
 'base_budget','base_laminar','base_display_iff','base_full',
 'even_budget','even_laminar','even_display_iff',
 'even_hierarchy_guarantee','odd_hierarchy_guarantee']

def inner(module):
    s=(ROOT/'WeightedSmall'/f'{module}.lean').read_text()
    return s.split('namespace WeightedSmall\n',1)[1].rsplit('\nend WeightedSmall',1)[0].strip()

def outputs():
    texts=[inner(m) for m in MODULES]
    joined='\n\n'.join(texts)
    headers={m.group(1):m.group(0) for m in re.finditer(
        r'^theorem\s+(\w+)\b[\s\S]*?:= by',joined,re.M)}
    # Each theorem uses the same statement in the independent files.
    prefix='import Mathlib\n\nnamespace WeightedSmallChallenge\n'
    challenge=prefix+texts[0]+'\n\n'+'\n\n'.join(
        headers[t]+'\n  sorry' for t in TARGETS)+'\n\nend WeightedSmallChallenge\n'
    solution=prefix+joined+'\n\nend WeightedSmallChallenge\n'
    config={'challenge_module':'WeightedSmall.Challenge','solution_module':'WeightedSmall.Solution',
            'theorem_names':['WeightedSmallChallenge.'+t for t in TARGETS],
            'definition_names':[],'permitted_axioms':['propext','Quot.sound','Classical.choice'],
            'enable_nanoda':True}
    audit='import WeightedSmall\n\n'+'\n'.join(
        '#print axioms WeightedSmall.'+t for t in TARGETS)+'\n'
    return {'palomar/WeightedSmall/Challenge.lean':challenge,
            'palomar/WeightedSmall/Solution.lean':solution,
            'palomar/WeightedSmall/comparator.json':json.dumps(config,indent=2)+'\n',
            'scripts/Audit.lean':audit}

def main():
    p=argparse.ArgumentParser();p.add_argument('--check',action='store_true');args=p.parse_args()
    for name,data in outputs().items():
        path=ROOT/name
        if args.check:assert path.read_text()==data,name+' is stale'
        else:path.write_text(data)
    for module in MODULES:
        assert not re.search(r'\b(sorry|admit|axiom)\b',inner(module)),module
    sol=(ROOT/'palomar/WeightedSmall/Solution.lean').read_text()
    assert not re.search(r'\b(sorry|admit|axiom)\b',sol)
    print(f'{len(TARGETS)} targets; exact definition/signature/proof synchronization passed')
if __name__=='__main__':main()
