#!/usr/bin/env python3
"""Construct/check a standalone Challenge from the actual definition modules."""
from pathlib import Path
import argparse
root=Path(__file__).resolve().parents[1]
imports=[]
bodies=[]
for name in ['Defs','CostDefs','JointDefs']:
    lines=(root/'GDLCount'/f'{name}.lean').read_text().splitlines()
    body=[]
    for line in lines:
        if line.startswith('public import '):
            if 'GDLCount.' not in line and line not in imports:
                imports.append(line)
        elif line not in ('module','@[expose] public section'):
            body.append(line)
    bodies.append('\n'.join(body).strip())
statements='''namespace GDLCountChallenge

open GDLCount

noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Exact global-reconciliation count at every duplication/loss cost. -/
theorem histogram_coeff (s : SpeciesTree) (D L : ℕ)
    (t : Tree) (c : s.State) (k : ℕ) :
    (s.histogram D L t c).coeff k = s.numberAtCost D L t c k := by
  sorry

/-- A uniform input-size bound for every valid reconciliation. -/
theorem reconciliation_cost_bound (s : SpeciesTree) (D L : ℕ)
    (t : Tree) (a : Tree.Assignment s.State t)
    (ha : Tree.Global s.allowed (fun c d => compatible c.val d.val) t a) :
    Tree.cost (SpeciesTree.vertexCost D) (s.edgeCost L) t a ≤
      t.internal * (D + 2 * (L * s.vertices.card)) := by
  sorry

/-- The histogram has no coefficients beyond the degree bound. -/
theorem histogram_coeff_eq_zero (s : SpeciesTree) (D L : ℕ)
    (t : Tree) (c : s.State) (k : ℕ)
    (hk : t.internal * (D + 2 * (L * s.vertices.card)) < k) :
    (s.histogram D L t c).coeff k = 0 := by
  sorry

/-- The cumulative coefficients count all maps within an actual cost budget. -/
theorem histogram_budget (s : SpeciesTree) (D L : ℕ)
    (t : Tree) (c : s.State) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), (s.histogram D L t c).coeff k) =
      (Finset.univ.filter fun a : Tree.Assignment s.State t =>
        Tree.Global s.allowed (fun c d => compatible c.val d.val) t a ∧
        Tree.root t a = c ∧
        Tree.cost (SpeciesTree.vertexCost D) (s.edgeCost L) t a ≤ K).card := by
  sorry

/-- One encoded histogram recovers the complete joint duplication/loss profile. -/
theorem joint_count (s : SpeciesTree) (t : Tree)
    (c : s.State) (d l : ℕ) :
    s.numberAtEvents t c d l =
      if l < s.jointRadix t then
        (s.histogram (s.jointRadix t) 1 t c).coeff (s.jointRadix t * d + l)
      else 0 := by
  sorry

end GDLCountChallenge
'''
text='module\n\n'+'\n'.join(imports)+'\n\n@[expose] public section\n\n'+'\n\n'.join(bodies)+'\n\n'+statements
p=root/'palomar/GDLCount/Challenge.lean'
a=argparse.ArgumentParser();a.add_argument('--check',action='store_true');opts=a.parse_args()
if opts.check:
    if p.read_text()!=text: raise SystemExit('Challenge definitions or statements are out of sync')
    print('Standalone Challenge matches definition modules exactly')
else:
    p.write_text(text)
    solution=statements.replace('  sorry','  exact SpeciesTree.histogram_coeff s D L t c k',1)
    solution=solution.replace('  sorry','  exact SpeciesTree.reconciliation_cost_bound s D L t a ha',1)
    solution=solution.replace('  sorry','  exact SpeciesTree.histogram_coeff_eq_zero s D L t c k hk',1)
    solution=solution.replace('  sorry','  exact SpeciesTree.histogram_budget s D L t c K',1)
    solution=solution.replace('  sorry','  exact SpeciesTree.joint_count s t c d l',1)
    (root/'palomar/GDLCount/Solution.lean').write_text('module\n\npublic import GDLCount.Joint\n\n@[expose] public section\n\n'+solution)
