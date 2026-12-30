#!/usr/bin/env python3
"""Regenerate independent Challenge and word-for-word Solution interfaces."""
from pathlib import Path
import re,json
ROOT=Path(__file__).resolve().parents[1]
TARGETS=[
 ('Bellman','value_lower','p x','Theorem 3: lower bound'),
 ('Bellman','value_attained','p a ha','Theorem 3: backtracking'),
 ('Bellman','bellman_exact','p','Theorem 3: global optimum'),
 ('Bellman','all_root_exact','rooted','Theorem 3: any vertex-rooted problem'),
 ('Bellman','remove_incoming','m i','Theorem 3: reuse identity'),
 ('Bellman','directed_work_bound','ends d K hK','Theorem 3: state-pair count'),
 ('Symmetry','asymmetry_zero_iff','Q','Theorem 1: symmetry'),
 ('Symmetry','simultaneous_symmetry_iff','ends Q g','Theorem 1: simultaneous symmetry'),
 ('Symmetry','orbit_energy','ends Q h g','Theorem 1: transformation rule'),
 ('Symmetry','orbit_feasibility','ends Q observed h hh','Theorem 1: invariant feasibility'),
 ('Symmetry','orbit_scores','ends Q observed h hh','Theorem 1: invariant attainable scores'),
 ('Symmetry','tree_leaf_law_invariant','root ends pi Q g fixed ell','Theorem 1: actual tree-product law'),
 ('Symmetry','symmetry_forces_alignment','R anchor connected Q pi rows cols g fixed hs','Theorem 2: necessary alignment'),
 ('Symmetry','distinct_marginal_criterion','R anchor connected Q pi rows cols injective observed ha candidate hc','Theorem 2: complete criterion'),
 ('Fixture','fixture_coefficients','','Theorem 4: exact finite certificate'),
 ('Fixture','fixture_polynomial','t s u','Theorem 4: literal matrix polynomial'),
 ('Fixture','fixture_global_and_local','t h0 h1','Theorem 4: interval gaps'),
 ('Fixture','fixture_probability_matrices','t h0 h1','Theorem 4: positive compatible edge laws'),
 ('Fixture','unbounded_local_ratio','K hK','Theorem 4: positive-optimum unbounded ratio'),
]
context='''\nnamespace GlobalSymmetryChallenge\nopen GlobalSymmetry\nopen scoped BigOperators\nnoncomputable section\nvariable {S A V E H L : Type} [DecidableEq S] [Fintype A] [Fintype V] [Fintype E]\n\n'''
defs=(ROOT/'lean/GlobalSymmetry/Defs.lean').read_text()
challenge=defs+'\n-- END CANONICAL DEFINITIONS\n'+context
solution='import GlobalSymmetry.Main\n'+context
for module,name,args,source in TARGETS:
 text=(ROOT/f'lean/GlobalSymmetry/{module}.lean').read_text()
 match=re.search(r'(?m)^theorem '+re.escape(name)+r'\b[\s\S]*? := by',text)
 if not match:raise ValueError(name)
 header=match.group()[:-len(' := by')]
 challenge+=f'/-- {source}. -/\n'+header+' := by\n  sorry\n\n'
 solution+=f'/-- {source}. -/\n'+header+f' := by\n  exact GlobalSymmetry.{name}'+(' '+args if args else '')+'\n\n'
challenge+='end GlobalSymmetryChallenge\n';solution+='end GlobalSymmetryChallenge\n'
(ROOT/'lean/palomar/GlobalSymmetry/Challenge.lean').write_text(challenge)
(ROOT/'lean/palomar/GlobalSymmetry/Solution.lean').write_text(solution)
(ROOT/'checks/targets.json').write_text(json.dumps([dict(module=m,name=n,args=a,source=s) for m,n,a,s in TARGETS],indent=2)+'\n')
config={"challenge_module":"GlobalSymmetry.Challenge","solution_module":"GlobalSymmetry.Solution", "theorem_names":[f'GlobalSymmetryChallenge.{n}' for _,n,_,_ in TARGETS],"definition_names":[],"permitted_axioms":["propext","Quot.sound","Classical.choice"],"enable_nanoda":True}
(ROOT/'lean/palomar/GlobalSymmetry/comparator.json').write_text(json.dumps(config,indent=2)+'\n')
print(f'Synchronized {len(TARGETS)} independent targets')
