module

public import ViterbiGumbel.Defs

set_option autoImplicit false

public section

namespace ViterbiGumbel

open scoped BigOperators
open Classical

theorem flank_loop_bounds {L : ℕ} (hL : 0 < L) (q : ℝ) (hq : hitMode q) :
    0 < flankLoop L q ∧ flankLoop L q < 1 ∧ 0 ≤ repeatFactor L q := by
  sorry

theorem one_domain_reduction {L : ℕ} (hL : 0 < L)
    (q : ℝ) (hq : hitMode q) (W : Interval L → ℝ)
    (hW : ∀ I, 0 ≤ W I) (hsmall : repeatFactor L q * oneDomainMax q W ≤ 1) :
    viterbiOdds q W = layoutFactor L q * oneDomainMax q W := by
  sorry

theorem segment_shift_bound {A : Type} {L : ℕ} (Y : A → ℝ) (d e : ℝ)
    (least most : ℕ) (x : Fin L → A) :
    |segmentMax Y d least most x - segmentMax Y e least most x| ≤ (most : ℝ) * |d-e| := by
  sorry

theorem multiplier_properties (α : ℝ) (hα : 1 < α) :
    0 < rho α ∧ rho α < 1 ∧
      nonlattice nullLetter (fun a => Real.log (multiplier α a)) ∧
      (∑ a : Fin 3, nullLetter a * Real.rpow (multiplier α a) α) = 1 := by
  sorry

theorem multiplier_negative_drift (α : ℝ) (hα : 1 < α) :
    (∑ a : Fin 3, nullLetter a * Real.log (multiplier α a)) < 0 := by
  sorry

theorem background_insert_odds (α : ℝ) (hα : 1 < α) :
    0 < homogeneousLoop α ∧ homogeneousLoop α < 1 ∧
      (∑ a : Fin 3, homogeneousNull α a * Real.rpow (multiplier α a) α) = 1 ∧
      ∀ a : Fin 3, (1-homogeneousLoop α)/(homogeneousLoop α * multiplier α a) < 1 := by
  sorry

theorem ungapped_log_odds_moment {A : Type} [Fintype A] (r Q : A → ℝ)
    (hr : ∀ a, 0 < r a) (hQ : ∀ a, 0 < Q a) (hQsum : ∑ a, Q a = 1) :
    (∑ a, r a * Real.exp (Real.log (Q a / r a))) = 1 := by
  sorry

end ViterbiGumbel
