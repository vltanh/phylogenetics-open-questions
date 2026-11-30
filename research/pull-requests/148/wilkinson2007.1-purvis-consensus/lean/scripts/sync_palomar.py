#!/usr/bin/env python3
"""Produce independent Challenge and full Solution from the same source text.
No Lean compiler is invoked. --check verifies byte-for-byte reproducibility.
"""
from pathlib import Path
import argparse, json, re
ROOT=Path(__file__).resolve().parents[1]
LIB=ROOT/'PurvisConsensus'
DEST=ROOT/'palomar/PurvisConsensus'
MODULES=['Defs','Minimum','Data','Certificate','Main','Weights']
TARGETS=['parsimony_is_minimum','exact_optimizer','strict_gap','strict_consensus_exact',
         'five_failures','unanimous_relations_incompatible','exact_weight_cone',
         'exact_unique_weight_cone_nonnegative','exact_unique_weight_cone','central_weight_interval']
NS='PurvisConsensusChallenge'

def body(module):
    return re.sub(r'^import .*\n','',(LIB/f'{module}.lean').read_text(),flags=re.M).strip()

def outputs():
    allsrc='\n\n'.join(body(m) for m in MODULES)
    full='import Mathlib\n\n-- Generated complete independent solution; source reviewed, not compiled.\n'+allsrc.replace('PurvisConsensus',NS)+'\n'
    defs=(LIB/'Defs.lean').read_text().split('-- BEGIN SHARED DEFINITIONS\n',1)[1].split('-- END SHARED DEFINITIONS',1)[0]
    sigs=[]
    for name in TARGETS:
        m=re.search(r'^theorem '+re.escape(name)+r'\b[\s\S]*? :=',allsrc,re.M)
        assert m,name
        sigs.append(m.group()+' by\n  sorry\n')
    challenge=('import Mathlib\n\n-- Independent problem interface. The only intentional holes are theorem targets.\n'+
               defs.replace('PurvisConsensus',NS)+'\nnamespace '+NS+'\n\n'+'\n'.join(sigs)+'\nend '+NS+'\n')
    comparator={'challenge_module':'PurvisConsensus.Challenge','solution_module':'PurvisConsensus.Solution',
        'theorem_names':[NS+'.'+n for n in TARGETS],'definition_names':[],
        'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
    audit='import PurvisConsensus.Weights\n\n'+''.join('#print axioms PurvisConsensus.'+n+'\n' for n in TARGETS)
    return {DEST/'Challenge.lean':challenge,DEST/'Solution.lean':full,
        DEST/'comparator.json':json.dumps(comparator,indent=2)+'\n',ROOT/'scripts/Audit.lean':audit}

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--check',action='store_true');args=p.parse_args()
    for file,text in outputs().items():
        if args.check: assert file.read_text()==text,file
        else: file.write_text(text)
    print('Palomar definitions, theorem signatures, and complete Solution: synchronized')
