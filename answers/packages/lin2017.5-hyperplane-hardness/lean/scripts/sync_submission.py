#!/usr/bin/env python3
"""Copy independent definitions and literal target signatures into Palomar modules."""
from pathlib import Path
import json
ROOT=Path(__file__).resolve().parents[1]
TARGETS=[
 ('Gap','gap_two_smallest','z i j hji hij hsecond'),
 ('Reduction','localization','H x hsmall'),
 ('Reduction','reduced_le_loss','H hH x hsmall'),
 ('Reduction','cube_loss_eq_reduced','H hH x hx'),
 ('Rounding','binary_rounding','H x hx'),
 ('Rounding','repair_binary','H hH y hy'),
 ('Reduction','extract_hitting_set','H hH x'),
 ('Reduction','hitting_set_witness','H C hC'),
 ('Reduction','threshold_equivalence','H hH k'),
 ('Reduction','optimum_equality','H hH C hC hmin'),
 ('Reduction','approximation_transfer','H hH x α τ hx'),
 ('Reduction','identical_row_circuit','a y i'),
]
def declaration(module,name):
 s=(ROOT/'HyperplaneHardness'/f'{module}.lean').read_text()
 start=s.index('theorem '+name+' ')
 end=s.index(' := by',start)
 return s[start:end]
definitions=(ROOT/'HyperplaneHardness/Defs.lean').read_text()
definitions=definitions.replace('namespace HyperplaneHardness','namespace HyperplaneHardnessChallenge').replace('end HyperplaneHardness','end HyperplaneHardnessChallenge')
definitions=definitions.rsplit('end HyperplaneHardnessChallenge',1)[0]
variables='''\nvariable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]\nvariable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]\n\n'''
# Defs already declares both variable groups; do not redeclare them.
challenge=definitions+'\n'
solution=definitions.replace('import Mathlib','import HyperplaneHardness.Reduction')+'\n'
for module,name,args in TARGETS:
 sig=declaration(module,name)
 challenge+=sig+' := by\n  sorry\n\n'
 solution+=sig+' := by\n  exact HyperplaneHardness.'+name+' '+args+'\n\n'
challenge+='end HyperplaneHardnessChallenge\n'
solution+='end HyperplaneHardnessChallenge\n'
folder=ROOT/'palomar/HyperplaneHardness'
(folder/'Challenge.lean').write_text(challenge)
(folder/'Solution.lean').write_text(solution)
config={'challenge_module':'HyperplaneHardness.Challenge','solution_module':'HyperplaneHardness.Solution',
 'theorem_names':['HyperplaneHardnessChallenge.'+name for _,name,_ in TARGETS],
 'definition_names':[], 'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
(folder/'comparator.json').write_text(json.dumps(config,indent=2)+'\n')
print(f'Synchronized {len(TARGETS)} independent Challenge/Solution targets.')
