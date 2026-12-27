#!/usr/bin/env python3
"""Deterministically generate independent Challenge and proof-replay Solution."""
from pathlib import Path
import json,re
ROOT=Path(__file__).resolve().parents[1]
MODULES=['Defs','Basic','Classification','Converse','Main','Population','Levels']
TARGETS=['auto_transitive','orbit_eq_of_overlap','full_of_two_rows',
 'orbit_clade_iff_cylinder','invariant_hierarchy_refines','source_hierarchy_invariant',
 'level_transitive','fixed_tree_iff_levels','invariant_risk_classification',
 'finite_mean_classification','population_mean_classification',
 'forbidden_clade_witness','approximate_symmetry_bound']
DEST=ROOT/'palomar'/'SymmetricMean'

def translated(text):
 text=re.sub(r'^import .*\n','',text,flags=re.M)
 return re.sub(r'\bSymmetricMean\b','SymmetricMeanChallenge',text).strip()+'\n'

def signatures():
 text='\n'.join((ROOT/'SymmetricMean'/f'{m}.lean').read_text() for m in MODULES)
 out={}
 for name in TARGETS:
  match=re.search(r'\b(?:theorem|lemma)\s+'+re.escape(name)+r'\b[\s\S]*?\s:=\sby\b',text)
  if not match:raise RuntimeError(name)
  out[name]=match.group(0).rsplit(':=',1)[0].rstrip()
 return out

def expected():
 defs=translated((ROOT/'SymmetricMean'/'Defs.lean').read_text())
 challenge='import Mathlib\n\n'+defs+'\nnamespace SymmetricMeanChallenge\nopen MeasureTheory\n\n'
 for name,header in signatures().items():challenge+=header+' := by\n  sorry\n\n'
 challenge+='end SymmetricMeanChallenge\n'
 solution='import Mathlib\n\n'+ '\n'.join(translated((ROOT/'SymmetricMean'/f'{m}.lean').read_text()) for m in MODULES)
 return challenge,solution

if __name__=='__main__':
 DEST.mkdir(parents=True,exist_ok=True)
 challenge,solution=expected()
 (DEST/'Challenge.lean').write_text(challenge)
 (DEST/'Solution.lean').write_text(solution)
 (DEST/'comparator.json').write_text(json.dumps({
  'challenge_module':'SymmetricMean.Challenge', 'solution_module':'SymmetricMean.Solution',
  'theorem_names':['SymmetricMeanChallenge.'+n for n in TARGETS],
  'definition_names':[], 'permitted_axioms':['propext','Quot.sound','Classical.choice'],
  'enable_nanoda':True},indent=2)+'\n')
 audit='import SymmetricMean.Levels\n\n'+'\n'.join('#print axioms SymmetricMean.'+n for n in TARGETS)+'\n'
 (ROOT/'scripts'/'Audit.lean').write_text(audit)
 print(f'Generated {len(TARGETS)} target statements and full independent proof replay.')
