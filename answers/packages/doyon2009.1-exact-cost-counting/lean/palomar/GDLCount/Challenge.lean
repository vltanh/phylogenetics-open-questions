module

public import GDLCount.JointDefs

@[expose] public section

-- Shared imports contain definitions only; proof modules are not imported.

namespace GDLCountChallenge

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
