module

public import ReconciliationUncertainty.Defs

@[expose] public section

namespace ReconciliationUncertainty

open ReconciliationUncertainty.Tree

private theorem crossingTree {α : Type} [DecidableEq α] (G : Tree α) (X : Finset α) :
    directCrossings G X false =
      (((leaves G).filter fun x => decide (x ∈ X)).length : ℝ) -
      (((localSplits G).filter fun p => decide (p.1 ∪ p.2 ⊆ X)).length : ℝ) -
      (if support G ⊆ X then 1 else 0) := by
  induction G with
  | leaf x =>
    by_cases h : x ∈ X <;> simp [directCrossings, leaves, localSplits, support, h]
  | node a b ha hb =>
    have e : support (node a b) = support a ∪ support b := by simp [support, leaves]
    simp [directCrossings] at ha hb
    rw [e]
    by_cases ca : support a ⊆ X <;> by_cases cb : support b ⊆ X <;>
      simp [directCrossings, leaves, localSplits, Finset.union_subset_iff, ca, cb, ha, hb] <;>
      ring

theorem crossing_exposure {α : Type} [DecidableEq α] (P : Law α) (X : Finset α)
    (stem : Bool) :
    avg P (fun G => directCrossings G X stem) = exposure P stem X := by
  induction P with
  | nil => simp [exposure, leavesWithin, internalWithin, rootWithin, avg]
  | cons p ps ih =>
    have h := crossingTree p.2 X
    cases stem <;>
      simp [exposure, leavesWithin, internalWithin, rootWithin, avg, directCrossings] at h ih ⊢ <;>
      rw [h, ih] <;> by_cases c : support p.2 ⊆ X <;> simp [c] <;> ring

end ReconciliationUncertainty
