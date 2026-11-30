#!/usr/bin/env python3
"""Copy independent definitions and check exact Challenge/Solution signatures.

This checks source alignment only. It does not run Lean or the Comparator.
"""
from pathlib import Path
import argparse
import json
import re

ROOT=Path(__file__).resolve().parents[1]
TARGETS={
 'source_residual':'D',
 'residual_nonneg':'hD',
 'pendant_nonneg':'hD',
 'mean_pos':'hD',
 'cutoff_interval':'T F G m c hm',
 'cutoff_exists':'T F G m hm hF',
 'jc_quartets':'a b c d t',
 'jc_triplet':'a b c d t',
 'jc_pendant':'a b c d t',
 'jc_filter_exists':'ha ha1 hb hb1 hc hc1 hd hd1 ht ht1',
 'jc_boundary_ratio':'ha hb hc hd',
 'robust_corners':'T F m δ s hδ hs',
 'robust_interval':'T F m δ s hδ hs hm',
 'optimal_radius':'T F m δ hm hF hTF hδ',
 'midpoint_robust':'T F m δ hm hF hTF hδ hδr',
}


def expected():
    defs=(ROOT/'ThresholdCalibration/Defs.lean').read_text()
    defs=defs.replace('namespace ThresholdCalibration','namespace ThresholdCalibrationChallenge')
    defs=defs.replace('end ThresholdCalibration','end ThresholdCalibrationChallenge')
    defs=defs.removesuffix('end ThresholdCalibrationChallenge\n')
    src=(ROOT/'ThresholdCalibration/Main.lean').read_text()
    statements={}
    for name in TARGETS:
        m=re.search(r'^theorem '+name+r'\b[\s\S]*? := by',src,re.M)
        if not m: raise ValueError(name)
        statements[name]=m.group(0).removesuffix(' := by')
    challenge=defs+'\n'
    solution=defs.replace('import Mathlib','import ThresholdCalibration.Main')+'\n'
    for name,args in TARGETS.items():
        challenge+=statements[name]+' := by\n  sorry\n\n'
        solution+=statements[name]+' := by\n  exact ThresholdCalibration.'+name+' '+args+'\n\n'
    challenge+='end ThresholdCalibrationChallenge\n'
    solution+='end ThresholdCalibrationChallenge\n'
    comparator={
      'challenge_module':'ThresholdCalibration.Challenge',
      'solution_module':'ThresholdCalibration.Solution',
      'theorem_names':['ThresholdCalibrationChallenge.'+n for n in TARGETS],
      'definition_names':[],
      'permitted_axioms':['propext','Quot.sound','Classical.choice'],
      'enable_nanoda':True,
    }
    audit='import ThresholdCalibration.Main\n\n'+'\n'.join('#print axioms ThresholdCalibration.'+n for n in TARGETS)+'\n'
    return {'Challenge.lean':challenge,'Solution.lean':solution,
            'comparator.json':json.dumps(comparator,indent=2)+'\n'},audit


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true');args=parser.parse_args()
    expected_files,audit=expected()
    for name,content in expected_files.items():
        path=ROOT/'palomar/ThresholdCalibration'/name
        if args.check: assert path.read_text()==content,name
        else: path.write_text(content)
    path=ROOT/'scripts/Audit.lean'
    if args.check: assert path.read_text()==audit,'Audit.lean'
    else:path.write_text(audit)
    proof_files=list((ROOT/'ThresholdCalibration').glob('*.lean'))+[ROOT/'palomar/ThresholdCalibration/Solution.lean']
    for path in proof_files:
        assert not re.search(r'\b(sorry|admit|axiom)\b',path.read_text()),path
    print(f'{len(TARGETS)} exact statement pairs; definitions synchronized; source admission scan passed.')


if __name__=='__main__':main()
