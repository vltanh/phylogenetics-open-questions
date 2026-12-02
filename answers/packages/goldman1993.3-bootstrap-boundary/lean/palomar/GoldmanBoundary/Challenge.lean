import GoldmanBoundary.Defs

open scoped BigOperators
open Filter GoldmanBoundary

namespace GoldmanBoundaryChallenge

theorem one_site_separates_constants {A : Type} (constant : A → Prop)
    (laws : Set (A → ℝ))
    (hconstant : ∀ a, constant a → sSup ((fun p : A → ℝ => p a) '' laws) = 1/4)
    (hother : ∀ a, ¬constant a →
      0 < sSup ((fun p : A → ℝ => p a) '' laws) ∧
        sSup ((fun p : A → ℝ => p a) '' laws) ≤ 1/16) (a : A) :
    oneSiteGain laws a = 2 * Real.log 4 ↔ constant a := by
  sorry

theorem fit_and_decomposition {N : ℕ} (hN : 0 < N) (f : Fin N → Fin 16) :
    IsGreatest ((fun p => iidLaw (nucleotidePairLaw p) f) '' Set.Icc (0:ℝ) (3/4))
      (iidLaw (nucleotidePairLaw (fittedP f)) f) ∧
    discrepancy f = multGain (matchesCount f) + multGain (differencesCount f) +
      binGain N (mismatches f) (fittedP f) := by
  sorry

theorem tail_mixture (N : ℕ) (p x : ℝ) (hp : p ∈ Set.Icc (0:ℝ) (3/4)) :
    upperTail (N := N) p x =
      ∑ k : Fin (N+1), (N.choose k.val : ℝ) * p^k.val * (1-p)^(N-k.val) *
        conditionalWeight N k x := by
  sorry

theorem interior_limit (p x : ℝ) (hp : 0 < p) (hp' : p < 3/4) :
    Tendsto (fun n : ℕ => cdf (n+1) p x) atTop (nhds (chiCDF 14 x)) := by
  sorry

theorem rare_limit (λrate x : ℝ) (hλ : 0 < λrate) :
    Tendsto (fun n : ℕ => cdf (n+1) (λrate / ((n : ℝ)+1)) x)
      atTop (nhds (rareLimitCDF λrate x)) := by
  sorry

theorem bootstrap_inconsistent (λrate x : ℝ) (hλ : 0 < λrate) (hx : 0 < x) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      δ ≤ probabilityOf (iidLaw (N := n+1) (nucleotidePairLaw (λrate / ((n : ℝ)+1))))
        (fun f => ε < |cdf (n+1) (fittedP f) x - cdf (n+1) (λrate / ((n : ℝ)+1)) x|) := by
  sorry

theorem six_site_fitted_tail_size :
    probabilityOf (iidLaw (N := 6) (nucleotidePairLaw (18/25)))
      (fun f => upperTail (N := 6) (fittedP f) (discrepancy f) ≤ 1/20) =
        514305787 / 10000000000 := by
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
