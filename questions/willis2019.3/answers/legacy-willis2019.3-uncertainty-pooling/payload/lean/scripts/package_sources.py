#!/usr/bin/env python3
"""Deterministically generate independent Challenge and proof-replay Solution."""
from pathlib import Path
import json,re
ROOT=Path(__file__).resolve().parents[1]
MODULES=['Defs', 'Scores', 'Atomic', 'Sharp', 'LawBridge', 'Sparse', 'Inference', 'Products']
TARGETS=['mean_iff_risk_minimum', 'atomic_moment_feasible', 'realize_moments', 'atomic_risk_formula', 'one_study_score_bounds', 'attain_one_study_score_sparse', 'upper_pool_valid', 'pooled_score_bounds', 'sharp_identification_interval', 'atomic_summary_iff_compatible', 'atomic_pool_mean_iff_score', 'sharp_atomic_identification', 'arbitrary_atomic_bounds', 'atomic_no_ray_flip', 'atomic_origin_identified', 'realize_two_supported', 'three_atomic_card', 'sharp_three_atom_identification', 'point_moments', 'universal_pooling_iff_folded', 'score_lipschitz', 'score_lipschitz_sharp', 'confidence_transfer', 'line_summary_exact', 'product_sharp_intervals', 'product_risk_minimum', 'product_score_bound']
DEST=ROOT/'palomar'/'UncertaintyPooling'

def translated(text):
 text=re.sub(r'^import .*\n','',text,flags=re.M)
 return re.sub(r'\bUncertaintyPooling\b','UncertaintyPoolingChallenge',text).strip()+'\n'

def signatures():
 text='\n'.join((ROOT/'UncertaintyPooling'/f'{m}.lean').read_text() for m in MODULES)
 out={}
 for name in TARGETS:
  match=re.search(r'\b(?:theorem|lemma)\s+'+re.escape(name)+r'\b[\s\S]*?\s:=\sby\b',text)
  if not match:raise RuntimeError(name)
  out[name]=match.group(0).rsplit(':=',1)[0].rstrip()
 return out

def expected():
 defs=translated((ROOT/'UncertaintyPooling'/'Defs.lean').read_text())
 challenge='import Mathlib\n\n'+defs+'\nnamespace UncertaintyPoolingChallenge\nopen MeasureTheory\n\n'
 for name,header in signatures().items():challenge+=header+' := by\n  sorry\n\n'
 challenge+='end UncertaintyPoolingChallenge\n'
 solution='import Mathlib\n\n'+ '\n'.join(translated((ROOT/'UncertaintyPooling'/f'{m}.lean').read_text()) for m in MODULES)
 return challenge,solution

if __name__=='__main__':
 DEST.mkdir(parents=True,exist_ok=True)
 challenge,solution=expected()
 (DEST/'Challenge.lean').write_text(challenge)
 (DEST/'Solution.lean').write_text(solution)
 (DEST/'comparator.json').write_text(json.dumps({
  'challenge_module':'UncertaintyPooling.Challenge', 'solution_module':'UncertaintyPooling.Solution',
  'theorem_names':['UncertaintyPoolingChallenge.'+n for n in TARGETS],
  'definition_names':[], 'permitted_axioms':['propext','Quot.sound','Classical.choice'],
  'enable_nanoda':True},indent=2)+'\n')
 audit='import UncertaintyPooling.Products\n\n'+'\n'.join('#print axioms UncertaintyPooling.'+n for n in TARGETS)+'\n'
 (ROOT/'scripts'/'Audit.lean').write_text(audit)
 print(f'Generated {len(TARGETS)} target statements and full independent proof replay.')
