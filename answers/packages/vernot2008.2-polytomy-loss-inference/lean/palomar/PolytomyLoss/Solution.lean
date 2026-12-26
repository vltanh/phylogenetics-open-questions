import PolytomyLoss.Source
import PolytomyLoss.OptimalHistory

/- Source-reviewed proof draft; no compilation is claimed. -/

namespace PolytomyLossChallenge

open PolytomyLoss
universe u
variable {α : Type u} [DecidableEq α] [Fintype α]

theorem chargedFree_absorb (s : Summary α) (required incoming : Finset α) :
    s.value (incoming ∪ required) = s.value required ↔
      incoming ⊆ chargedFree s required := by
  exact PolytomyLoss.chargedFree_absorb s required incoming

theorem summary_isLeast (program : Program α) (incoming : Finset α) :
    IsLeast {cost : ℕ | History program incoming cost} (program.summary.value incoming) := by
  exact PolytomyLoss.summary_isLeast program incoming

theorem uniform_one_surcharge (program : Program α) (incoming : Finset α) :
    program.summary.base ≤ program.summary.value incoming ∧
      program.summary.value incoming ≤ program.summary.base + 1 := by
  exact PolytomyLoss.uniform_one_surcharge program incoming

theorem zero_surcharge_iff (program : Program α) (incoming : Finset α) :
    program.summary.value incoming = program.summary.base ↔
      incoming ⊆ program.summary.free := by
  exact PolytomyLoss.zero_surcharge_iff program incoming

theorem child_state_eq (kept parentSupport childSupport : Finset α)
    (h : Disjoint kept childSupport) :
    (kept ∪ parentSupport) \ childSupport =
      kept ∪ (parentSupport \ childSupport) := by
  exact PolytomyLoss.child_state_eq kept parentSupport childSupport h

theorem source_history_iff (component : Component α)
    {incoming : Finset α} {cost : ℕ}
    (hf : Disjoint incoming component.support) :
    SourceHistory component incoming cost ↔
      History component.asProgram incoming cost := by
  exact PolytomyLoss.source_history_iff component hf

theorem source_summary_isLeast (component : Component α) (incoming : Finset α)
    (hf : Disjoint incoming component.support) :
    IsLeast {cost : ℕ | SourceHistory component incoming cost}
      (component.asProgram.summary.value incoming) := by
  exact PolytomyLoss.source_summary_isLeast component incoming hf

theorem component_optimum (component : Component α) :
    IsLeast {cost : ℕ | SourceHistory component
        (Finset.univ \ component.support) cost}
      (component.asProgram.summary.value (Finset.univ \ component.support)) := by
  exact PolytomyLoss.component_optimum component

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
  exact PolytomyLoss.split_choice_optimal_iff left right incoming kept toLeft

theorem split_zero_choice_iff (left right : Summary α)
    (incoming kept toLeft : Finset α)
    (hfree : incoming ⊆ left.free ∪ right.free) :
    (edgeCharge incoming kept + left.value toLeft + right.value (kept \ toLeft) =
      (splitSummary left right).value incoming) ↔
    kept = incoming ∧ incoming \ right.free ⊆ toLeft ∧ toLeft ⊆ left.free := by
  exact PolytomyLoss.split_zero_choice_iff left right incoming kept toLeft hfree

theorem split_positive_choice_iff (left right : Summary α)
    (incoming kept toLeft : Finset α)
    (hfree : ¬incoming ⊆ left.free ∪ right.free) :
    (edgeCharge incoming kept + left.value toLeft + right.value (kept \ toLeft) =
      (splitSummary left right).value incoming) ↔
    (kept ≠ incoming ∧ toLeft ⊆ left.free ∧ kept \ toLeft ⊆ right.free) ∨
    (kept = incoming ∧ (incoming \ right.free ⊆ toLeft ∨ toLeft ⊆ left.free)) := by
  exact PolytomyLoss.split_positive_choice_iff left right incoming kept toLeft hfree

theorem split_paid_families_disjoint (left right : Summary α)
    (incoming toLeft : Finset α)
    (hfree : ¬incoming ⊆ left.free ∪ right.free) :
    ¬(incoming \ right.free ⊆ toLeft ∧ toLeft ⊆ left.free) := by
  exact PolytomyLoss.split_paid_families_disjoint left right incoming toLeft hfree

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
  exact PolytomyLoss.dup_choice_optimal_iff left right needLeft needRight incoming kept

theorem split_history_optimal_iff {left right : Program α}
    {incoming kept toLeft : Finset α} {cl cr : ℕ}
    (hl : History left toLeft cl) (hr : History right (kept \ toLeft) cr) :
    edgeCharge incoming kept + cl + cr =
        (Program.split left right).summary.value incoming ↔
      cl = left.summary.value toLeft ∧
      cr = right.summary.value (kept \ toLeft) ∧
      edgeCharge incoming kept + left.summary.value toLeft +
        right.summary.value (kept \ toLeft) =
          (splitSummary left.summary right.summary).value incoming := by
  exact PolytomyLoss.split_history_optimal_iff hl hr

theorem dup_history_optimal_iff {left right : Program α}
    {dl dr incoming kept : Finset α} {cl cr : ℕ}
    (hl : History left (kept ∪ dl) cl) (hr : History right (kept ∪ dr) cr) :
    edgeCharge incoming kept + cl + cr =
        (Program.duplicate dl dr left right).summary.value incoming ↔
      cl = left.summary.value (kept ∪ dl) ∧
      cr = right.summary.value (kept ∪ dr) ∧
      edgeCharge incoming kept + left.summary.value (kept ∪ dl) +
        right.summary.value (kept ∪ dr) =
          (dupSummary dl dr left.summary right.summary).value incoming := by
  exact PolytomyLoss.dup_history_optimal_iff hl hr

theorem choice_child_value (s : Summary α) (need kept : Finset α) :
    s.value (kept ∪ need) = s.value need + surcharge (chargedFree s need) kept := by
  exact PolytomyLoss.choice_child_value s need kept

end PolytomyLossChallenge
