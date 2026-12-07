module

public import GoldmanBoundary.Defs

public section

namespace GoldmanBoundaryChallenge

open scoped BigOperators
open GoldmanBoundary

theorem one_site_separates_constants {A : Type} (constant : A → Prop)
    (laws : Set (A → ℝ))
    (hconstant : ∀ a, constant a → sSup ((fun p : A → ℝ => p a) '' laws) = 1/4)
    (hother : ∀ a, ¬constant a →
      0 < sSup ((fun p : A → ℝ => p a) '' laws) ∧
        sSup ((fun p : A → ℝ => p a) '' laws) ≤ 1/16) (a : A) :
    oneSiteGain laws a = 2 * Real.log 4 ↔ constant a := by
  sorry

theorem fitted_rate_maximizes_likelihood {N : ℕ} (hN : 0 < N) (f : Fin N → Fin 16) :
    IsGreatest ((fun p => iidLaw (nucleotidePairLaw p) f) '' Set.Icc (0:ℝ) (3/4))
      (iidLaw (nucleotidePairLaw (fittedP f)) f) := by
  sorry

theorem tail_mixture (N : ℕ) (p x : ℝ) (hp : p ∈ Set.Icc (0:ℝ) (3/4)) :
    upperTail (N := N) p x =
      ∑ k : Fin (N+1), (N.choose k.val : ℝ) * p^k.val * (1-p)^(N-k.val) *
        conditionalWeight N k x := by
  sorry

theorem six_site_rejection_table_mixture :
    let conditional : Fin 7 → ℚ :=
      ![19/1024, 1/16, 1/32, 43/2304, 71/2304, 211/3456, 1669/13824]
    (∑ k : Fin 7, (Nat.choose 6 k.val : ℚ) * (18/25)^k.val *
      (7/25)^(6-k.val) * conditional k) = 514305787 / 10000000000 ∧
      (1/20 : ℚ) < 514305787 / 10000000000 := by
  sorry

theorem no_mismatch_probability (N : ℕ) (p : ℝ) :
    probabilityOf (iidLaw (N := N) (nucleotidePairLaw p)) (fun f => mismatches f = 0) =
      (1-p)^N := by
  sorry

theorem finite_bootstrap_gap_from_no_mismatches (N : ℕ) (p x eps : ℝ)
    (hp : p ∈ Set.Icc (0 : ℝ) (3/4))
    (hg : eps < |cdf N 0 x - cdf N p x|) :
    (1-p)^N ≤ probabilityOf (iidLaw (N := N) (nucleotidePairLaw p))
      (fun f => eps < |cdf N (fittedP f) x - cdf N p x|) := by
  sorry

theorem invariant_conditional_tail {A G : Type} [Fintype A] [DecidableEq G]
    (N : ℕ) (classOf : A → G) (p : A → ℝ) (hp : Probability p)
    (hinvariant : ∀ a b, classOf a = classOf b → p a = p b)
    (stat : (Fin N → A) → ℝ) (α : ℝ) (hα : α ∈ Set.Icc (0:ℝ) 1) :
    probabilityOf (iidLaw p) (fun f => conditionalTail classOf stat f ≤ α) ≤ α := by
  sorry

theorem composite_tail_valid (N : ℕ) (p α : ℝ)
    (hp : p ∈ Set.Icc (0:ℝ) (3/4)) (hα : α ∈ Set.Icc (0:ℝ) 1) :
    probabilityOf (iidLaw (N := N) (nucleotidePairLaw p))
      (fun f => compositeTail f ≤ α) ≤ α := by
  sorry

end GoldmanBoundaryChallenge
