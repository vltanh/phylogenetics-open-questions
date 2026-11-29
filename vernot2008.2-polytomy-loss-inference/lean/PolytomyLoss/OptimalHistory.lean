import PolytomyLoss.Main
import PolytomyLoss.AllOptimal

namespace PolytomyLoss

universe u
variable {α : Type u} [DecidableEq α] [Fintype α]

/-- A complete split history is optimal exactly when both child histories and
the local choice are optimal. Together with `split_choice_optimal_iff`, this
is a lossless recursive description of every optimum. -/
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
  have hleft := history_lower_bound hl
  have hright := history_lower_bound hr
  have hlocal := split_transition_lower left.summary right.summary incoming kept toLeft
  change edgeCharge incoming kept + cl + cr =
      (splitSummary left.summary right.summary).value incoming ↔ _
  omega

/-- The same exact optimal-substructure equivalence at a required duplication. -/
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
  have hleft := history_lower_bound hl
  have hright := history_lower_bound hr
  have hlocal := dup_transition_lower left.summary right.summary dl dr incoming kept
  change edgeCharge incoming kept + cl + cr =
      (dupSummary dl dr left.summary right.summary).value incoming ↔ _
  omega

end PolytomyLoss
