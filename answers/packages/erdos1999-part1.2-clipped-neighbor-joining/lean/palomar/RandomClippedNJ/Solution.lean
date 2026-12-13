import RandomClippedNJ.Defs

open scoped BigOperators
open Filter RandomClippedNJ

namespace RandomClippedNJChallenge

/-- Lemma 1, summing deviations for independent classes and discarded close leaves. -/
theorem separated_class_bound {X : Type} [Fintype X]
    (R closeDeviation : ℝ) (K n : ℕ) (m : X → ℕ) (deviation : X → ℝ)
    (hR : 0 ≤ R) (hn : 1 ≤ n) (hK : Fintype.card X ≤ K)
    (hsize : (∑ c, m c) ≤ n) (hclose : |closeDeviation| ≤ R * K)
    (hfar : ∀ c, |deviation c| ≤ R * Real.sqrt (3 * (m c : ℝ) * Real.log n)) :
    |closeDeviation + ∑ c, deviation c| / n ≤ rowTolerance n K R := by
  sorry

/-- Lemma 1, the finite union bound for all terminal paths. -/
theorem terminal_error_budget (n L r : ℕ) (minLength γ : ℝ)
    (hn : 1 ≤ n) (hL : 1 ≤ L) (hg : 0 < γ)
    (hr : Real.log L + (2 + γ) * Real.log n ≤ minLength * r) :
    (n : ℝ) ^ 2 * L * Real.exp (-minLength * r) ≤ Real.rpow (n : ℝ) (-γ) := by
  sorry

/-- Lemma 2, finite exponential moment of a truncated binary branching process. -/
theorem binary_mgf_bound (s : ℕ) :
    binaryMGF (1 / (100 * ((s : ℝ) + 1) ^ 2)) s ≤ 2 := by
  sorry

/-- Section 2, nearly equal row averages leave the short pair strictly ahead. -/
theorem shorter_pair_wins {X : Type} [Fintype X]
    (d : X → X → ℝ) (i j k l : X) (μ ε : ℝ)
    (hn : 3 ≤ Fintype.card X)
    (hrow : ∀ x, |averageRow d x - μ| ≤ ε)
    (hgap : (4 * ε * Fintype.card X) / ((Fintype.card X : ℝ) - 2) <
      d k l - d i j) :
    score d i j < score d k l := by
  sorry

/-- Theorem 3, the uniform-tree radius bound implies vanishing row error. -/
theorem uniform_row_window (L K : ℕ → ℕ) (a C : ℝ)
    (ha : 0 < a) (hC : 0 ≤ C)
    (hL : Tendsto L atTop atTop)
    (hK : ∀ᶠ n in atTop, (K n : ℝ) ≤
      C * (Real.log (L n) + Real.log (n : ℝ)) ^ 3 * Real.log (n : ℝ))
    (hbudget : Tendsto (fun n =>
      (Real.log (L n : ℝ)) ^ 5 * (Real.log (n : ℝ)) ^ 2 / n) atTop (nhds 0)) :
    Tendsto (fun n => rowTolerance n (K n) (a * Real.log (L n))) atTop (nhds 0) := by
  sorry

/-- Theorem 4, five gap ranks yield the interior Yule--Harding witness. -/
theorem favorable_gap_count
    (good : Finset (Equiv.Perm (Fin 5)))
    (hgood : ∀ p, p ∈ good ↔ isGoodGapOrder p) :
    good.card = 8 := by
  sorry

/-- Theorem 4, a sublinear deterministic radius bound also controls the row error. -/
theorem yule_row_window (L K : ℕ → ℕ) (a b α C : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hα : α < 1) (hC : 0 ≤ C)
    (hL : ∀ᶠ n in atTop, Real.log (L n : ℝ) ≤ b * Real.log (n : ℝ))
    (hK : ∀ᶠ n in atTop, (K n : ℝ) ≤ C * Real.rpow (n : ℝ) α) :
    Tendsto (fun n => rowTolerance n (K n) (a * Real.log (L n))) atTop (nhds 0) := by
  sorry


/-- Theorems 3 and 4, combining the uniform row, local-distance and topology events. -/
theorem failure_probability_limit
    (wrong badRows badShortPairs absentFringe : ℕ → ℝ)
    (hwrong : ∀ n, wrong n ≤ 1)
    (hunter : ∀ᶠ n in atTop,
      1 - (badRows n + badShortPairs n + absentFringe n) ≤ wrong n)
    (hrows : Tendsto badRows atTop (nhds 0))
    (hpairs : Tendsto badShortPairs atTop (nhds 0))
    (hfringe : Tendsto absentFringe atTop (nhds 0)) :
    Tendsto wrong atTop (nhds 1) := by
  sorry

end RandomClippedNJChallenge
