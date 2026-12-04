import RareStateSelection.Defs

namespace RareStateSelection

noncomputable section

theorem equal_input_fixed_determinant (theta epsilon : ℝ) :
    (equalInput theta (replace epsilon)).det = theta ^ 3 := by
  sorry

theorem shared_stem_tv_bound (m : ℕ) (hm : 1 ≤ m) (theta epsilon : ℝ)
    (positive : 0 < theta) (short : theta < 1) (nonnegative : 0 ≤ epsilon) (mass : epsilon ≤ 1) :
    tv (experiment m theta epsilon false) (experiment m theta epsilon true) ≤
      rareBound m theta epsilon := by
  sorry

theorem two_candidate_selection_bound (m k : ℕ) (hm : 1 ≤ m) (theta epsilon : ℝ)
    (positive : 0 < theta) (short : theta < 1) (nonnegative : 0 ≤ epsilon) (mass : epsilon ≤ 1)
    (chooseSecond : (Fin k → SpineLabel m → State) → ℝ)
    (decision : ∀ x, chooseSecond x ∈ Set.Icc (0 : ℝ) 1) :
    let P := experiment m theta epsilon false
    let Q := experiment m theta epsilon true
    (∑ x, iidLaw P x * (1 - chooseSecond x) + iidLaw Q x * chooseSecond x) / 2 ≤
      (1 + (k : ℝ) * rareBound m theta epsilon) / 2 := by
  sorry

theorem hellinger_event_bound {Ω : Type} [Fintype Ω] (P Q : Ω → ℝ)
    (hP : probabilityVector P) (hQ : probabilityVector Q) (event : Finset Ω) :
    |eventMass P event - eventMass Q event| ≤
      2 * Real.sqrt (squaredHellinger P Q * eventMass P event) + squaredHellinger P Q := by
  sorry

theorem normalized_edge_correlation {p q theta lo hi : ℝ}
    (positive : 0 < p) (upper : p ≤ 3/4) (child : 0 < q)
    (decreases : q ≤ p) (retained : theta * p ≤ q)
    (lo_pos : 0 < lo) (lo_le : lo ≤ theta) (theta_le : theta ≤ hi) (hi_lt : hi < 1) :
    let correlation := theta * Real.sqrt (p * (1 - p) / (q * (1 - q)))
    lo / 2 ≤ correlation ∧ correlation ≤ Real.sqrt hi := by
  sorry

theorem quartet_hellinger_gap {Ω : Type} [Fintype Ω] [DecidableEq Ω] (P Q : Ω → ℝ)
    (hP : probabilityVector P) (hQ : probabilityVector Q)
    (event : Fin 4 → Finset Ω) (s t a eta hi : ℝ)
    (positive : 0 < s) (massBound : ∀ i, eventMass P (event i) ≤ t)
    (targetMass : s ≤ t) (signal : 0 < a) (signalUpper : a ≤ 1)
    (eta_pos : 0 < eta) (eta_lt : eta < 1)
    (retainsGap : hi * (1 + eta) ^ 2 < (1 - eta) ^ 2)
    (positiveCov : ∀ i j, i ≠ j → a * s / 4 ≤ covariance P event i j)
    (trueLeft : covariance P event 0 2 * covariance P event 1 3 ≤
      hi * (covariance P event 0 1 * covariance P event 2 3))
    (trueRight : covariance P event 0 3 * covariance P event 1 2 ≤
      hi * (covariance P event 0 1 * covariance P event 2 3))
    (disagrees : covariance Q event 0 1 * covariance Q event 2 3 ≤
        covariance Q event 0 2 * covariance Q event 1 3 ∨
      covariance Q event 0 1 * covariance Q event 2 3 ≤
        covariance Q event 0 3 * covariance Q event 1 2) :
    (eta * a * s) ^ 2 / (4096 * t) ≤ squaredHellinger P Q := by
  sorry

theorem finite_rounded_likelihood_tail {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (P : Ω → ℝ) (hP : probabilityVector P) (fits : Set (Ω → ℝ))
    (grid : Finset (Ω → ℝ)) (sigma : ℝ) (positive : 0 < sigma) (k : ℕ)
    (cover : ∀ Q ∈ fits, ∃ R ∈ grid,
      probabilityVector R ∧ (3 * sigma / 4) ^ 2 ≤ squaredHellinger P R ∧
      ∀ x, Real.exp (-sigma ^ 2 / 32) * Q x ≤ R x) :
    likelihoodTail P fits k (Real.exp (- (k : ℝ) * sigma ^ 2 / 16)) ≤
      (grid.card : ℝ) * Real.exp (- (k : ℝ) * sigma ^ 2 / 8) := by
  sorry

end
end RareStateSelection
