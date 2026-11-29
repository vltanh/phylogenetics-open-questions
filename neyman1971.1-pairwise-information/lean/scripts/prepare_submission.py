#!/usr/bin/env python3
"""Regenerate Palomar statements from the canonical definitions and proved theorem signatures.

Run from any working directory. No Lean proofs or comparator checks are changed.
Definitions remain in one file on both sides so auxiliary proof sharing agrees.
"""
from pathlib import Path
import re,json
root=Path(__file__).resolve().parents[1]
mods=['Defs','Main','Conditional','ConditionalBoundary','FibreExact','RelativeEntropy','Size','Boundary',
      'BoundaryFixed','Concrete','Information','Fisher']
selected={
 'same_summary_iff':('Main','x y'),
 'reconstruct_summary':('Conditional','x'),
 'fibre_eq_interval':('FibreExact','x'),
 'fibre_card_exact':('FibreExact','x'),
 'fibre_card_eq_one_iff':('FibreExact','x'),
 'fibre_eq_summary_interval':('FibreExact','s hs'),
 'summary_feasible_iff':('FibreExact','s'),
 'fibre_card_summary':('FibreExact','s hs'),
 'directFibre_eq_fibre':('FibreExact','s'),
 'sufficient_iff_constant_odds':('Main','p hp n hn'),
 'all_lengths_sufficient_iff_cubic':('Boundary','p'),
 'sufficient_iff_cubic':('Boundary','p hp n hn'),
 'sufficient_iff_cubic_or_disjoint':('BoundaryFixed','p hp n hn'),
 'sufficient_all_supports':('BoundaryFixed','p hp n'),
 'disjoint_boundary_periodicity':('BoundaryFixed','n hn'),
 'cross_compatible_iff_conditional':('ConditionalBoundary','hp hq n'),
 'conditional_tilt':('Conditional','hp s anchor x ha hx'),
 'conditional_kl':('RelativeEntropy','hp hq s anchor ha'),
 'kl_chain_rule':('RelativeEntropy','Ω w v hw hv'),
 'fibre_card_le':('Size','s'),
 'maximum_fibre_size':('Size','n'),
 'symmetricStar_odds_differ':('Concrete','hk'),
 'information_loss_rank_one':('Information','Ω w hw p dp dq'),
 'dna_local_information_preserved':('Information','Ω w hw dq'),
}
texts={m:(root/'PairwiseInformation'/f'{m}.lean').read_text() for m in mods}
base=texts['Defs']
base=base[:base.rfind('end PairwiseInformation')]
base+='\nopen scoped BigOperators\n\n'
base+='end PairwiseInformation\n\nnamespace PairwiseInformationChallenge\nopen PairwiseInformation\n\n'
sol='\n'.join('import PairwiseInformation.'+m for m in mods if m!='Defs')+'\n\nnamespace PairwiseInformationChallenge\nopen PairwiseInformation\n\n'
for name,(mod,args) in selected.items():
 start=texts[mod].index('theorem '+name+' ')
 stop=texts[mod].index(':= by',start)
 head=texts[mod][start:stop].rstrip()
 base+=head+' := by\n  sorry\n\n'
 sol+=head+' := by\n  exact PairwiseInformation.'+name+' '+args+'\n\n'
base+='end PairwiseInformationChallenge\n'
sol+='end PairwiseInformationChallenge\n'
pal=root/'palomar/PairwiseInformation';pal.mkdir(parents=True,exist_ok=True)
(pal/'Challenge.lean').write_text(base)
(pal/'Solution.lean').write_text(sol)
config={'challenge_module':'PairwiseInformation.Challenge','solution_module':'PairwiseInformation.Solution','theorem_names':['PairwiseInformationChallenge.'+n for n in selected],'definition_names':[],'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
(pal/'comparator.json').write_text(json.dumps(config,indent=2)+'\n')
print("Regenerated Challenge.lean, Solution.lean, and comparator.json")
