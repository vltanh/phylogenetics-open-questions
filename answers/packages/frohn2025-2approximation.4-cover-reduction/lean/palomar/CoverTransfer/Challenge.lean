module

public import CoverTransfer.Defs

public section

namespace CoverTransfer
theorem recover_covers {V : Type} [DecidableEq V] (edges : Finset (V × V)) (selected : Finset V) :
    Covers edges (recover edges selected) := by
  sorry

theorem recover_card_bound {V : Type} [DecidableEq V] (edges : Finset (V × V)) (selected : Finset V) :
    (recover edges selected).card ≤ selected.card + (missed edges selected).card := by
  sorry

theorem recover_budget {V : Type} [DecidableEq V] (edges : Finset (V × V)) (selected : Finset V) (score : ℕ)
    (charge : 2 * selected.card + 2 * (missed edges selected).card ≤ score) :
    Covers edges (recover edges selected) ∧ 2 * (recover edges selected).card ≤ score := by
  sorry

theorem exact_optimum_from_charges {V : Type} [DecidableEq V] (edges : Finset (V × V)) (selected bestCover : Finset V)
    (score : ℕ) (minimum : ∀ cover, Covers edges cover → bestCover.card ≤ cover.card)
    (charge : 2 * selected.card + 2 * (missed edges selected).card ≤ score)
    (upper : score ≤ 2 * bestCover.card) :
    score = 2 * bestCover.card := by
  sorry

theorem fixed_factor_transfers {V : Type} [DecidableEq V] (edges : Finset (V × V)) (selected : Finset V) (score tau : ℕ)
    (factor : ℝ) (charge : 2 * selected.card + 2 * (missed edges selected).card ≤ score)
    (approx : (score : ℝ) ≤ factor * (2 * (tau : ℝ))) :
    Covers edges (recover edges selected) ∧ ((recover edges selected).card : ℝ) ≤ factor * tau := by
  sorry

theorem gap_parameter (factor : ℝ) (h : factor < 2) :
    ∃ m : ℕ, 4 ≤ m ∧ factor * ((m : ℝ) / 2 + 1) < (m : ℝ) - 1 := by
  sorry

end CoverTransfer
