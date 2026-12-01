#!/usr/bin/env python3
"""Generate or check the independent Challenge and library-backed Solution.

Declarations are copied literally from the library. The Challenge imports only
Mathlib and copies the definition block; it never imports the proof library.
"""
import argparse, json, re
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
TARGETS=[
 ('Probability','expectation_avoid','Lemma 1','w hw A S'),
 ('Probability','expectation_disjoint_product','Lemma 1','w hw A B S T hST'),
 ('Counting','meanAvoid_count','Proposition 2','U m A x'),
 ('Estimator','rarefiedPD_affine','Proposition 2','U m hm edges cuts length x'),
 ('Estimator','expected_rarefiedPD','Proposition 2','w hw U m hm edges cuts length'),
 ('Estimator','covarianceEstimate_unbiased','Theorem 3','w hw U m k hmk edges cuts length'),
 ('Estimator','varianceEstimate_unbiased','Theorem 3','w hw U m hm edges cuts length'),
 ('Counting','pair_count_table','Theorem 4','U A B hAU hBU m k'),
 ('Counting','disjointAvoid_table','Theorem 4','U m k A B x'),
 ('Estimator','pair_table_term_count','Theorem 4','edges m'),
 ('Obstruction','bernstein_degree','Theorem 5','n f'),
 ('Obstruction','expected_twoTipCurve','Theorem 5','n m hm q'),
 ('Obstruction','twoTipMean_leading','Theorem 5','m hm'),
 ('Obstruction','twoTipCovariance_high_coefficient','Theorem 5','n m k hm hk hn'),
 ('Obstruction','no_unbiased_covariance_below_threshold','Theorem 5','n m k hm0 hk0 hm hk hn'),
 ('Obstruction','twoTip_unbiased_covariance_iff','Theorem 5','n m k hm0 hk0 hm hk'),
 ('Obstruction','negative_variance_example','Proposition 6',''),
]

def shared():
 text=(ROOT/'UnconditionalPD/Defs.lean').read_text()
 return text.split('-- BEGIN SHARED DEFINITIONS\n')[1].split('-- END SHARED DEFINITIONS')[0]

def header(module,name):
 text=(ROOT/f'UnconditionalPD/{module}.lean').read_text()
 start=text.index(f'theorem {name}')
 end=text.index(' := by',start)
 return text[start:end]

def outputs():
 pre='namespace UnconditionalPDChallenge\nopen Finset Polynomial UnconditionalPD\nvariable {I Ω E : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]\n\n'
 challenge='import Mathlib\n\nnamespace UnconditionalPD\nopen Finset\n\n-- BEGIN SHARED DEFINITIONS\n'+shared()+'-- END SHARED DEFINITIONS\n\nend UnconditionalPD\n\n'+pre
 solution='import UnconditionalPD.Main\n\n'+pre
 for module,name,paper,args in TARGETS:
  h=header(module,name)
  challenge+=f'/- {paper}. Deliberate independent challenge placeholder. -/\n'+h+' := by\n  sorry\n\n'
  solution+=f'/- {paper}. Exact library statement. -/\n'+h+f' := by\n  exact UnconditionalPD.{name}' + (f' {args}' if args else '') + '\n\n'
 challenge+='end UnconditionalPDChallenge\n'
 solution+='end UnconditionalPDChallenge\n'
 comparator={
   'challenge_module':'UnconditionalPD.Challenge',
   'solution_module':'UnconditionalPD.Solution',
   'theorem_names':[f'UnconditionalPDChallenge.{name}' for _,name,_,_ in TARGETS],
   'definition_names':[f'UnconditionalPD.{name}' for name in
     re.findall(r'^(?:noncomputable )?def ([A-Za-z_][A-Za-z_0-9]*)\b', shared(), re.M)],
   'permitted_axioms':['propext','Quot.sound','Classical.choice'],
   'enable_nanoda':True,
 }
 return {'Challenge.lean':challenge,'Solution.lean':solution,
         'comparator.json':json.dumps(comparator,indent=2)+'\n'}

if __name__=='__main__':
 parser=argparse.ArgumentParser(); parser.add_argument('--write',action='store_true'); parser.add_argument('--check',action='store_true')
 args=parser.parse_args(); out=ROOT/'palomar/UnconditionalPD'
 for name,text in outputs().items():
  path=out/name
  if args.write: path.write_text(text)
  else: assert path.read_text()==text, f'Out of sync: {path}'
 print(f'{len(TARGETS)} literal target signatures and shared definitions synchronized.')
