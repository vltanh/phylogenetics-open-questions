#!/usr/bin/env python3
"""Build/check independent Challenge and matching Solution without elaboration."""
from pathlib import Path
import argparse
import json
import re

ROOT=Path(__file__).resolve().parents[1]
TARGETS=[
('window_train_cons','Lemma 2.1'),
('histogram_a','Proposition 2.2, A words'),
('histogram_c','Proposition 2.2, C words'),
('histogram_ca','Proposition 2.2, CA words'),
('histogram_ac','Proposition 2.2, AC words'),
('histogram_other','Proposition 2.2, remaining words'),
('short_profile_fibre','Theorem 3.1'),
('interior_permutation_data','Corollary 3.2'),
('arbitrary_bound_mosaic_profiles','Theorem 4.1, general run values'),
('family_lengths','Theorem 4.1, length and cut'),
('family_single_crossover','Theorem 4.1, aligned crossover'),
('family_novel','Theorem 4.1, novelty'),
('family_profiles','Theorem 4.1, all short profiles'),
('no_raw_parent_classifier','Corollary 4.2, deterministic'),
('family_randomized_error_sum','Corollary 4.2, sum of errors'),
('family_worst_error','Corollary 4.2, worst error'),
('equal_histograms_equal_moments','Corollary 4.3'),
('greedy_filter_lower','Lemma 5.1, suffix occurrence filter'),
('suffix_recurrence','Lemma 5.1, successor recurrence'),
('suffix_terminal','Lemma 5.1, terminal recurrence'),
('suffix_boundary_summary','Lemma 5.1, suffix summary'),
('prefix_summary_extend','Lemma 5.1, prefix extension'),
]


def generate():
    canonical=(ROOT/'RTDMosaic/Defs.lean').read_text()
    canonical=canonical[canonical.index('namespace RTDMosaic'):]
    sources='\n'.join(p.read_text() for p in sorted((ROOT/'RTDMosaic').glob('*.lean')))
    headers=[]
    for name,_ in TARGETS:
        found=re.findall(r'(?ms)^theorem '+re.escape(name)+r'\b(.*?)\s*:= by',sources)
        if len(found)!=1:
            raise ValueError((name,len(found)))
        headers.append('theorem '+name+found[0].rstrip())
    public='\nnamespace RTDMosaicChallenge\nopen RTDMosaic\n\n'
    challenge='import Mathlib\n\n'+canonical+public
    solution='import RTDMosaic.Main\n\n'+public
    for (name,_),header in zip(TARGETS,headers):
        challenge+=header+' := by\n  sorry\n\n'
        # Statements refer to the same canonical definitions, exactly as in the
        # reference package. Solution never imports Challenge.
        # Extract names of the outer theorem binders; proof wrappers must apply
        # all explicit parameters, not merely cite the unapplied theorem.
        prefix=header[len('theorem '+name):]
        binders=[]; depth=0; start=None
        for i,ch in enumerate(prefix):
            if ch==':' and depth==0:
                break
            if ch in '({[':
                if depth==0: start=i+1
                depth+=1
            elif ch in ')}]':
                depth-=1
                if depth==0 and start is not None:
                    names=prefix[start:i].split(':',1)[0].strip().split()
                    binders.extend(names)
        solution+=header+' := by\n  exact RTDMosaic.'+name+' '+' '.join(binders)+'\n\n'
    challenge+='end RTDMosaicChallenge\n'
    solution+='end RTDMosaicChallenge\n'
    comparator={
      'challenge_module':'RTDMosaic.Challenge','solution_module':'RTDMosaic.Solution',
      'theorem_names':['RTDMosaicChallenge.'+name for name,_ in TARGETS],
      'definition_names':[], 'permitted_axioms':['propext','Quot.sound','Classical.choice'],
      'enable_nanoda':True}
    audit='import RTDMosaic.Main\n\n'+'\n'.join('#print axioms RTDMosaic.'+name for name,_ in TARGETS)+'\n'
    files={ROOT/'palomar/RTDMosaic/Challenge.lean':challenge,
           ROOT/'palomar/RTDMosaic/Solution.lean':solution,
           ROOT/'palomar/RTDMosaic/comparator.json':json.dumps(comparator,indent=2)+'\n',
           ROOT/'scripts/Audit.lean':audit}
    return files


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true');args=parser.parse_args()
    for path,text in generate().items():
        if args.check:
            assert path.read_text()==text, f'out of synchronization: {path}'
        else:
            path.write_text(text)
    print(f'{len(TARGETS)} independent Challenge/Solution targets synchronized; elaboration not run.')


if __name__=='__main__': main()
