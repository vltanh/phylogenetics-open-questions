#!/usr/bin/env python3
"""Generate independent Challenge and replayed Solution; --check writes nothing."""
from pathlib import Path
import argparse, re, json
BASE=Path(__file__).resolve().parents[1]
TARGETS=['history_count','pattern_bounds','payoff_exact','score_histogram_exact',
'mass_histogram_exact','accuracy_grouped','mass_grouped','normalized_mass',
'weights_nonnegative','physical_channel','physical_mass','single_leaf_formula',
'accuracy_formula','sign_criterion','fixed_signal_formula','witness_123',
'cubic_small_alphabet','dominance_through_122','strict_dominance_through_122',
'uniform_counterexamples','sharp_alphabet_cutoff','alphabet_limit_error']

def body(p):
    s=p.read_text()
    return s.split('namespace EqualEdgeFitch\n',1)[1].rsplit('\nend EqualEdgeFitch',1)[0].strip()+'\n'

def expected():
    defs=body(BASE/'EqualEdgeFitch/Defs.lean')
    proofs='\n'.join(body(BASE/'EqualEdgeFitch'/f'{n}.lean') for n in ['History','Formula','Threshold'])
    found={m.group(1):proofs[m.start():proofs.index(':= by',m.start())].rstrip()
           for m in re.finditer(r'^theorem\s+(\w+)\b',proofs,re.M)}
    assert all(t in found for t in TARGETS)
    head='import Mathlib\n\nnoncomputable section\n\nset_option autoImplicit false\nset_option maxRecDepth 3200\nset_option maxHeartbeats 1800000\nset_option Elab.async false\n\nnamespace EqualEdgeFitchChallenge\n\n'
    challenge=head+defs+'\n'+'\n\n'.join(found[t]+' := by\n  sorry' for t in TARGETS)+'\n\nend EqualEdgeFitchChallenge\n'
    solution=head+defs+'\n'+proofs+'\nend EqualEdgeFitchChallenge\n'
    comparator={'challenge_module':'EqualEdgeFitch.Challenge','solution_module':'EqualEdgeFitch.Solution',
      'theorem_names':['EqualEdgeFitchChallenge.'+t for t in TARGETS],
      'definition_names':[],'permitted_axioms':['propext','Quot.sound','Classical.choice'],
      'enable_nanoda':True}
    audit='import EqualEdgeFitch.Main\n\n'+'\n'.join('#print axioms EqualEdgeFitch.'+t for t in TARGETS)+'\n'
    return {'palomar/EqualEdgeFitch/Challenge.lean':challenge,
            'palomar/EqualEdgeFitch/Solution.lean':solution,
            'palomar/EqualEdgeFitch/comparator.json':json.dumps(comparator,indent=2)+'\n',
            'scripts/Audit.lean':audit}

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');a=ap.parse_args()
    for name,text in expected().items():
        path=BASE/name
        if a.check:assert path.read_text()==text, 'out-of-sync '+name
        else:path.parent.mkdir(parents=True,exist_ok=True);path.write_text(text)
    print(('Verified' if a.check else 'Generated')+f' independent definitions, proof replay, and {len(TARGETS)} targets.')
if __name__=='__main__':main()
