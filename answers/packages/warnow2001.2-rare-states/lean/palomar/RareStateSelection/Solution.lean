module
public import RareStateSelection.Main
public noncomputable section

namespace RareStateSelectionChallenge
open RareStateSelection

theorem equal_input_fixed_determinant (theta epsilon : ℝ) :
    (equalInput theta (replace epsilon)).det = theta ^ 3 :=
  RareStateSelection.equal_input_fixed_determinant theta epsilon

theorem tv_le_coupling {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (P Q : Ω → ℝ) (joint : Ω → Ω → ℝ)
    (nonnegative : ∀ i j, 0 ≤ joint i j)
    (leftMarginal : ∀ i, (∑ j, joint i j) = P i)
    (rightMarginal : ∀ j, (∑ i, joint i j) = Q j) :
    tv P Q ≤ ∑ i, ∑ j, if i = j then 0 else joint i j :=
  RareStateSelection.tv_le_coupling P Q joint nonnegative leftMarginal rightMarginal

theorem iid_tv_bound {Ω : Type} [Fintype Ω] (P Q : Ω → ℝ)
    (hP : probabilityVector P) (hQ : probabilityVector Q) (k : ℕ) :
    tv (fun x : Fin k → Ω => iidLaw P x) (fun x : Fin k → Ω => iidLaw Q x) ≤
      (k : ℝ) * tv P Q :=
  RareStateSelection.iid_tv_bound P Q hP hQ k

theorem iid_selection_bound {Ω : Type} [Fintype Ω] (P Q : Ω → ℝ)
    (hP : probabilityVector P) (hQ : probabilityVector Q) (k : ℕ)
    (chooseSecond : (Fin k → Ω) → ℝ)
    (decision : ∀ x, chooseSecond x ∈ Set.Icc (0 : ℝ) 1) :
    (∑ x, (iidLaw P x * (1 - chooseSecond x) + iidLaw Q x * chooseSecond x)) / 2 ≤
      (1 + (k : ℝ) * tv P Q) / 2 :=
  RareStateSelection.iid_selection_bound P Q hP hQ k chooseSecond decision

theorem stem_minor_mass (theta epsilon : ℝ) (m : ℕ) :
    (fun p => theta * p + (1 - theta) * epsilon)^[m] (3 / 4) =
      (3 / 4 : ℝ) * theta ^ m + (1 - theta ^ m) * epsilon :=
  RareStateSelection.stem_minor_mass theta epsilon m

theorem rare_bound_of_redraw_budget (m : ℕ) (theta epsilon : ℝ)
    (fidelity : 0 ≤ theta) (mass : 0 ≤ epsilon) :
    (fun p => theta * p + (1 - theta) * epsilon)^[m] (3 / 4) +
      12 * (1 - theta) * epsilon ≤ rareBound m theta epsilon :=
  RareStateSelection.rare_bound_of_redraw_budget m theta epsilon fidelity mass

theorem hellinger_event_bound {Ω : Type} [Fintype Ω] (P Q : Ω → ℝ)
    (hP : probabilityVector P) (hQ : probabilityVector Q) (event : Finset Ω) :
    |eventMass P event - eventMass Q event| ≤
      2 * Real.sqrt (squaredHellinger P Q * eventMass P event) + squaredHellinger P Q :=
  RareStateSelection.hellinger_event_bound P Q hP hQ event

theorem normalized_edge_correlation {p q theta lo hi : ℝ}
    (positive : 0 < p) (upper : p ≤ 3/4) (child : 0 < q)
    (decreases : q ≤ p) (retained : theta * p ≤ q)
    (lo_pos : 0 < lo) (lo_le : lo ≤ theta) (theta_le : theta ≤ hi) (hi_lt : hi < 1) :
    let correlation := theta * Real.sqrt (p * (1 - p) / (q * (1 - q)))
    lo / 2 ≤ correlation ∧ correlation ≤ Real.sqrt hi :=
  RareStateSelection.normalized_edge_correlation positive upper child decreases retained lo_pos lo_le theta_le hi_lt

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
    (eta * a * s) ^ 2 / (4096 * t) ≤ squaredHellinger P Q :=
  RareStateSelection.quartet_hellinger_gap P Q hP hQ event s t a eta hi positive massBound targetMass signal signalUpper eta_pos eta_lt retainsGap positiveCov trueLeft trueRight disagrees

theorem finite_rounded_likelihood_tail {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (P : Ω → ℝ) (hP : probabilityVector P) (fits : Set (Ω → ℝ))
    (validFits : ∀ Q ∈ fits, probabilityVector Q)
    (grid : Finset (Ω → ℝ)) (sigma : ℝ) (positive : 0 < sigma) (k : ℕ)
    (cover : ∀ Q ∈ fits, ∃ R ∈ grid,
      probabilityVector R ∧ (3 * sigma / 4) ^ 2 ≤ squaredHellinger P R ∧
      ∀ x, Real.exp (-sigma ^ 2 / 32) * Q x ≤ R x) :
    likelihoodTail P fits k (Real.exp (- (k : ℝ) * sigma ^ 2 / 16)) ≤
      (grid.card : ℝ) * Real.exp (- (k : ℝ) * sigma ^ 2 / 8) :=
  RareStateSelection.finite_rounded_likelihood_tail P hP fits validFits grid sigma positive k cover

end RareStateSelectionChallenge
