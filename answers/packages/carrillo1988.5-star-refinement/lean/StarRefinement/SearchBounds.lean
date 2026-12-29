module
public import StarRefinement.RefinementValue
@[expose] public noncomputable section
namespace StarRefinement
open scoped BigOperators

/-- The slot replacement step of manuscript theorem `ratio`, using `blocks` additivity. -/
theorem slot_replacement (d : Price α) (b : Fin k → Nat)
    (B C : Fin (p+1) → Aln α k) (anchors : Fin p → Col α k)
    (improves : ∀ j, cost d b (C j) ≤ cost d b (B j)) :
    cost d b (interleave C anchors) ≤ cost d b (interleave B anchors) := by
  rw [cost_interleave,cost_interleave]
  have sum_le := Finset.sum_le_sum (s := Finset.univ) (fun j _ => improves j)
  linarith

end StarRefinement
