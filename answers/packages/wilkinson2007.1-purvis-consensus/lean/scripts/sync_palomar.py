#!/usr/bin/env python3
"""Produce the independent Challenge and library-backed Solution from the same theorem headers.
No Lean compiler is invoked. --check verifies byte-for-byte reproducibility.
"""
from pathlib import Path
import argparse, json, re
ROOT=Path(__file__).resolve().parents[1]
LIB=ROOT/'PurvisConsensus'
DEST=ROOT/'palomar/PurvisConsensus'
MODULES = ['Minimum', 'Main', 'Weights']
TARGETS = {
    'parsimony_is_minimum': 'H col',
    'exact_optimizer': 't ht',
    'strict_gap': 't ht hne',
    'strict_consensus_exact': 'A',
    'five_failures': '',
    'unanimous_relations_incompatible': 't ht',
    'exact_weight_cone': 'a b c ha hb hc',
    'exact_unique_weight_cone_nonnegative': 'a b c ha hb hc',
    'exact_unique_weight_cone': 'a b c ha hb hc',
    'central_weight_interval': 'b hb',
}
NS='PurvisConsensusChallenge'

def body(module):
    return re.sub(r'^import .*\n','',(LIB/f'{module}.lean').read_text(),flags=re.M).strip()

def outputs():
    allsrc='\n\n'.join(body(m) for m in MODULES)
    defs = (LIB/'Defs.lean').read_text().split('-- BEGIN SHARED DEFINITIONS\n', 1)[1].split('-- END SHARED DEFINITIONS', 1)[0]
    challenge = ('import Mathlib\n\n' + defs + '\nnamespace ' + NS + '\n\nopen PurvisConsensus\n\n')
    solution = ('import PurvisConsensus.Minimum\nimport PurvisConsensus.Weights\n\nnamespace '
                + NS + '\n\nopen PurvisConsensus\n\n')
    for name, args in TARGETS.items():
        match = re.search(r'^theorem ' + re.escape(name) + r'\b[\s\S]*? :=', allsrc, re.M)
        assert match, name
        signature = match.group()
        challenge += signature + ' by\n  sorry\n\n'
        arguments = ' ' + args if args else ''
        solution += signature + f' by\n  exact PurvisConsensus.{name}{arguments}\n\n'
    challenge += 'end ' + NS + '\n'
    solution += 'end ' + NS + '\n'
    comparator={'challenge_module':'PurvisConsensus.Challenge','solution_module':'PurvisConsensus.Solution',
        'theorem_names':[NS+'.'+n for n in TARGETS],'definition_names':[],
        'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
    audit='import PurvisConsensus.Minimum\nimport PurvisConsensus.Weights\n\n'+''.join('#print axioms PurvisConsensus.'+n+'\n' for n in TARGETS)
    return {DEST/'Challenge.lean':challenge,DEST/'Solution.lean':solution,
        DEST/'comparator.json':json.dumps(comparator,indent=2)+'\n',ROOT/'scripts/Audit.lean':audit}

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--check',action='store_true');args=p.parse_args()
    for file,text in outputs().items():
        if args.check: assert file.read_text()==text,file
        else: file.write_text(text)
    print('Palomar definitions, theorem signatures, and Solution wrappers synchronized')
