import PolytomyLoss.Defs

/-!
# All locally optimal loss placements

The equalities below characterize every minimizing local choice after the
children have been summarized. They do not identify different edge placements.
For a source history, additionally impose the defining eligibility conditions
`kept ⊆ incoming` and (at a split) `toLeft ⊆ kept`.

These are source-reviewed proof drafts; no compilation is claimed.
-/

namespace PolytomyLoss

universe u
variable {α : Type u} [DecidableEq α]

private theorem choice_sdiff_swap (incoming toLeft rightFree : Finset α) :
    incoming \ toLeft ⊆ rightFree ↔ incoming \ rightFree ⊆ toLeft := by
  constructor
  · intro h a ha
    have haF : a ∈ incoming := (Finset.mem_sdiff.mp ha).1
    by_contra haL
    exact (Finset.mem_sdiff.mp ha).2
      (h (Finset.mem_sdiff.mpr ⟨haF, haL⟩))
  · intro h a ha
    have haF : a ∈ incoming := (Finset.mem_sdiff.mp ha).1
    by_contra haR
    exact (Finset.mem_sdiff.mp ha).2
      (h (Finset.mem_sdiff.mpr ⟨haF, haR⟩))

private theorem choice_cover (incoming toLeft leftFree rightFree : Finset α)
    (hl : toLeft ⊆ leftFree) (hr : incoming \ toLeft ⊆ rightFree) :
    incoming ⊆ leftFree ∪ rightFree := by
  intro a ha
  by_cases hal : a ∈ toLeft
  · exact Finset.mem_union.mpr (Or.inl (hl hal))
  · exact Finset.mem_union.mpr
      (Or.inr (hr (Finset.mem_sdiff.mpr ⟨ha, hal⟩)))

/-- Complete arithmetic characterization at a split, retaining both one-child
surcharge alternatives when the incoming set cannot be absorbed for free. -/
theorem split_choice_optimal_iff (left right : Summary α)
    (incoming kept toLeft : Finset α) :
    (edgeCharge incoming kept + left.value toLeft + right.value (kept \ toLeft) =
      (splitSummary left right).value incoming) ↔
    (if incoming ⊆ left.free ∪ right.free then
      kept = incoming ∧ toLeft ⊆ left.free ∧ incoming \ toLeft ⊆ right.free
    else
      (kept ≠ incoming ∧ toLeft ⊆ left.free ∧ kept \ toLeft ⊆ right.free) ∨
      (kept = incoming ∧
        ((¬toLeft ⊆ left.free ∧ incoming \ toLeft ⊆ right.free) ∨
         (toLeft ⊆ left.free ∧ ¬incoming \ toLeft ⊆ right.free)))) := by
  by_cases hk : kept = incoming
  · subst kept
    by_cases hf : incoming ⊆ left.free ∪ right.free <;>
      by_cases hl : toLeft ⊆ left.free <;>
      by_cases hr : incoming \ toLeft ⊆ right.free <;>
      simp [edgeCharge, Summary.value, splitSummary, surcharge, hf, hl, hr] <;>
      omega
  · by_cases hf : incoming ⊆ left.free ∪ right.free <;>
      by_cases hl : toLeft ⊆ left.free <;>
      by_cases hr : kept \ toLeft ⊆ right.free <;>
      simp [edgeCharge, Summary.value, splitSummary, surcharge, hk, hf, hl, hr] <;>
      omega

/-- With zero surcharge, no loss is placed above the split. All right-forbidden
species must go left; any overlap of the two free sets may go either way. -/
theorem split_zero_choice_iff (left right : Summary α)
    (incoming kept toLeft : Finset α)
    (hfree : incoming ⊆ left.free ∪ right.free) :
    (edgeCharge incoming kept + left.value toLeft + right.value (kept \ toLeft) =
      (splitSummary left right).value incoming) ↔
    kept = incoming ∧ incoming \ right.free ⊆ toLeft ∧ toLeft ⊆ left.free := by
  rw [split_choice_optimal_iff, if_pos hfree]
  rw [choice_sdiff_swap incoming toLeft right.free]
  tauto

/-- With positive surcharge, either a nonempty loss is placed above the split
and both children are free, or exactly one child pays the surcharge. The two
no-loss families are disjoint because the incoming set is not covered. -/
theorem split_positive_choice_iff (left right : Summary α)
    (incoming kept toLeft : Finset α)
    (hfree : ¬incoming ⊆ left.free ∪ right.free) :
    (edgeCharge incoming kept + left.value toLeft + right.value (kept \ toLeft) =
      (splitSummary left right).value incoming) ↔
    (kept ≠ incoming ∧ toLeft ⊆ left.free ∧ kept \ toLeft ⊆ right.free) ∨
    (kept = incoming ∧ (incoming \ right.free ⊆ toLeft ∨ toLeft ⊆ left.free)) := by
  have hnot : ¬(toLeft ⊆ left.free ∧ incoming \ toLeft ⊆ right.free) := by
    intro h
    exact hfree (choice_cover incoming toLeft left.free right.free h.1 h.2)
  have hswap := choice_sdiff_swap incoming toLeft right.free
  rw [split_choice_optimal_iff, if_neg hfree]
  tauto

/-- In the positive case the two no-loss families cannot overlap. -/
theorem split_paid_families_disjoint (left right : Summary α)
    (incoming toLeft : Finset α)
    (hfree : ¬incoming ⊆ left.free ∪ right.free) :
    ¬(incoming \ right.free ⊆ toLeft ∧ toLeft ⊆ left.free) := by
  intro h
  exact hfree (choice_cover incoming toLeft left.free right.free h.2
    ((choice_sdiff_swap incoming toLeft right.free).mpr h.1))

variable [Fintype α]

/-- Exact absorption formula, including the amount of the extra charge. -/
theorem choice_child_value (s : Summary α) (need kept : Finset α) :
    s.value (kept ∪ need) = s.value need + surcharge (chargedFree s need) kept := by
  by_cases hn : need ⊆ s.free <;>
    by_cases hk : kept ⊆ s.free <;>
    simp [Summary.value, surcharge, chargedFree, hn, hk, Finset.union_subset_iff]

/-- Complete minimizing choices at a required duplication. If the incoming
set is free, it must all pass down. Otherwise an above-edge loss may retain
exactly any free subset; passing everything is optimal precisely when one
of the two children, rather than both, incurs an extra unit. -/
theorem dup_choice_optimal_iff (left right : Summary α)
    (needLeft needRight incoming kept : Finset α) :
    (edgeCharge incoming kept + left.value (kept ∪ needLeft) +
      right.value (kept ∪ needRight) =
      (dupSummary needLeft needRight left right).value incoming) ↔
    (if incoming ⊆ chargedFree left needLeft ∩ chargedFree right needRight then
      kept = incoming
    else
      (kept ≠ incoming ∧
        kept ⊆ chargedFree left needLeft ∩ chargedFree right needRight) ∨
      (kept = incoming ∧
        ((¬incoming ⊆ chargedFree left needLeft ∧
            incoming ⊆ chargedFree right needRight) ∨
         (incoming ⊆ chargedFree left needLeft ∧
            ¬incoming ⊆ chargedFree right needRight)))) := by
  change (edgeCharge incoming kept + left.value (kept ∪ needLeft) +
    right.value (kept ∪ needRight) =
    left.value needLeft + right.value needRight +
      surcharge (chargedFree left needLeft ∩ chargedFree right needRight) incoming) ↔ _
  rw [choice_child_value left needLeft kept, choice_child_value right needRight kept]
  by_cases hk : kept = incoming
  · subst kept
    by_cases hl : incoming ⊆ chargedFree left needLeft <;>
      by_cases hr : incoming ⊆ chargedFree right needRight <;>
      simp [edgeCharge, surcharge, Finset.subset_inter_iff, hl, hr] <;> omega
  · by_cases hfl : incoming ⊆ chargedFree left needLeft <;>
      by_cases hfr : incoming ⊆ chargedFree right needRight <;>
      by_cases hkl : kept ⊆ chargedFree left needLeft <;>
      by_cases hkr : kept ⊆ chargedFree right needRight <;>
      simp [edgeCharge, surcharge, Finset.subset_inter_iff, hk, hfl, hfr, hkl, hkr] <;>
      omega

end PolytomyLoss
