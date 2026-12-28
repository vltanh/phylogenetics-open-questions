module

public import CoopSplitRefinement.Defs

set_option autoImplicit false

@[expose] public section

namespace CoopSplitRefinement
open Finset
open scoped BigOperators NNReal
noncomputable section

variable {m : ℕ} {G H : Graph m} {w : Fin m → ℝ≥0}
  {a b c : ℝ≥0} {x y z : ℕ} {s : Fin m} {tags : Finset (Fin m)}

set_option maxHeartbeats 1000000 in
lemma small_bad : ∀ a b : Fin 12, ¬ cutAdmissible {a,b} := by
  decide +kernel

set_option maxHeartbeats 1000000 in
/-- `lem:parts` The greedy cuts in the seven-taxon example are admissible and minimum. -/
theorem Proof.witness_partition :
    cutAdmissible {1, 7, 10} ∧ (∀ cuts, cutAdmissible cuts → 3 ≤ cuts.card) ∧
    greedy = [1, 7, 10] := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · intro cuts hc
    have h := hc.1.card_pos
    by_contra! small
    rcases (show cuts.card = 1 ∨ cuts.card = 2 by omega) with h1|h2
    · obtain ⟨t, rfl⟩ := card_eq_one.mp h1
      exact small_bad t t (by simpa)
    · obtain ⟨x, y, _, rfl⟩ := card_eq_two.mp h2
      exact small_bad x y hc
  · decide +kernel

end

end CoopSplitRefinement
