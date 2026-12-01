#!/usr/bin/env python3
"""Generate/check independent copied definitions and exact target signatures."""
from pathlib import Path
import argparse
import json
import re

ROOT=Path(__file__).resolve().parents[1]
TARGETS={
'walsh_linear':'n a b f g x',
'walsh_double':'n f x',
'walsh_constant':'n c x',
'walsh_maskDelta':'n s c x',
'walsh_shift':'n f s x',
'spectrum_positive':'n t x',
'spectrum_normalized':'n t',
'recoverLog_spectrum':'n t ht',
'spectrum_recoverLog':'n q hq hzero',
'spectrum_injective':'n t u ht hu h',
'sparse_membership':'n allowed q hq hzero',
'admissible_sparse_membership':'n allowed q hq hzero',
'flipProcess_transform':'n channels x',
'logProcess_spectrum':'n channels',
'physical_recovery':'n channels h',
'logProcess_nonnegative':'n channels h x',
'logProcess_mass':'n channels',
'k3p_recovery':'a b c',
'k3p_probability_sum':'a b c',
'k3p_inverse':'p hp',
'k3p_stochastic_iff':'a b c',
'k3p_log_channels':'u v w',
}

def signature(source,name):
    match=re.search(r'(?ms)^theorem '+re.escape(name)+r'\b(.*?)\s*:=',source)
    if not match: raise AssertionError(f'missing theorem {name}')
    return 'theorem '+name+match.group(1)

def build():
    defs=(ROOT/'PositiveSplitRecovery/Defs.lean').read_text()
    block=defs.split('namespace PositiveSplitRecovery\n',1)[1].rsplit('end PositiveSplitRecovery',1)[0].strip()
    source=(ROOT/'PositiveSplitRecovery/Main.lean').read_text()
    challenge='import Mathlib\n\nnoncomputable section\n\nnamespace PositiveSplitRecoveryChallenge\n\n'+block+'\n\n'
    solution='import PositiveSplitRecovery.Main\n\nnoncomputable section\n\nnamespace PositiveSplitRecoveryChallenge\n\n'+block+'\n\n'
    for name,args in TARGETS.items():
        sig=signature(source,name)
        challenge+=sig+' := by\n  sorry\n\n'
        solution+=sig+' := by\n  exact PositiveSplitRecovery.'+name+' '+args+'\n\n'
    challenge+='end PositiveSplitRecoveryChallenge\n'
    solution+='end PositiveSplitRecoveryChallenge\n'
    audit='import PositiveSplitRecovery.Main\nimport PositiveSplitRecovery.Solution\n\n'
    for name in TARGETS:
        audit+='#print axioms PositiveSplitRecovery.'+name+'\n'
        audit+='#print axioms PositiveSplitRecoveryChallenge.'+name+'\n'
    config={'challenge_module':'PositiveSplitRecovery.Challenge',
            'solution_module':'PositiveSplitRecovery.Solution',
            'theorem_names':['PositiveSplitRecoveryChallenge.'+x for x in TARGETS],
            'definition_names':[],
            'permitted_axioms':['propext','Quot.sound','Classical.choice'],
            'enable_nanoda':True}
    return {ROOT/'palomar/PositiveSplitRecovery/Challenge.lean':challenge,
            ROOT/'palomar/PositiveSplitRecovery/Solution.lean':solution,
            ROOT/'scripts/Audit.lean':audit,
            ROOT/'palomar/PositiveSplitRecovery/comparator.json':json.dumps(config,indent=2)+'\n'}

if __name__=='__main__':
    parser=argparse.ArgumentParser(); parser.add_argument('--check',action='store_true'); args=parser.parse_args()
    for path,content in build().items():
        if args.check: assert path.read_text()==content, f'out of sync: {path}'
        else: path.write_text(content)
    print(f'{len(TARGETS)} definition/signature targets '+('checked' if args.check else 'generated'))
