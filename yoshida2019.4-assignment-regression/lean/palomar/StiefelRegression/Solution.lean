import StiefelRegression.Main

namespace StiefelRegressionChallenge
open StiefelRegression

variable {R C I : Type*} [Fintype R] [Fintype C] [Fintype I]

/-- Lemma 1: concrete alternating reachable-row switch. Source-reviewed uncompiled draft. -/
theorem alternating_switch (w : R → C → ℝ) (f g : Matching R C)
    (i₀ : R) (hnot : ¬ Uses f (g i₀)) :
    ∃ f' g' : Matching R C,
      Within f f' (g i₀) ∧ Uses f' (g i₀) ∧
        weight w f' + weight w g' = weight w f + weight w g := by
  exact StiefelRegression.alternating_switch w f g i₀ hnot

/-- Proposition 2: expanded Stiefel circuits iff covering maximum assignments. Source-reviewed uncompiled draft. -/
theorem circuit_iff_loopFree [Nonempty (Matching R C)] (w : R → C → ℝ) :
    CircuitCondition w ↔ LoopFree w := by
  exact StiefelRegression.circuit_iff_loopFree w

/-- Section 2: assignment weight after subtracting fitted coordinates. Source-reviewed uncompiled draft. -/
theorem shifted_weight (A : R → C → ℝ) (y : C → ℝ) (f : Matching R C) :
    weight (shifted A y) f = weight A f - ∑ i, y (f i) := by
  exact StiefelRegression.shifted_weight A y f

/-- Equation (2): common offset for expanded maximal-minor terms. Source-reviewed uncompiled draft. -/
theorem circuit_term_shift (A : R → C → ℝ) (y : C → ℝ)
    (f : Matching R C) (j : C) (total : ℝ)
    (hs : (∑ i, y (f i)) + y j = total) :
    weight A f + y j = weight (shifted A y) f + total := by
  exact StiefelRegression.circuit_term_shift A y f j total hs

/-- Theorem 3: exact tropical-distance epigraph. Source-reviewed uncompiled draft. -/
theorem lossBound_iff_distance_le [Nonempty C] (x y : C → ℝ) (t : ℝ) :
    LossBound x y t ↔ tropicalDistance x y ≤ t := by
  exact StiefelRegression.lossBound_iff_distance_le x y t

/-- Theorem 3: total-distance sublevel equals epigraph sublevel. Source-reviewed uncompiled draft. -/
theorem regression_iff_distance [Nonempty C] (x : I → C → ℝ) (q : ℝ) :
    RegressionFeasible (R := by
  exact StiefelRegression.regression_iff_distance (R := R) x q

/-- Theorem 3: exact finite matching-branch reduction. Source-reviewed uncompiled draft. -/
theorem regression_iff_branch [Nonempty (Matching R C)]
    (x : I → C → ℝ) (q : ℝ) :
    RegressionFeasible (R := by
  exact StiefelRegression.regression_iff_branch (R := R) x q

/-- Section 4, eq:weak: rectangular assignment weak duality. Source-reviewed uncompiled draft. -/
theorem weak_duality (w : R → C → ℝ) (a : R → ℝ) (b : C → ℝ)
    (hd : DualFeasible w a b) (f : Matching R C) :
    weight w f ≤ DualValue a b := by
  exact StiefelRegression.weak_duality w a b hd f

/-- Theorem 4: certificate soundness, without strong-duality hypothesis. Source-reviewed uncompiled draft. -/
theorem dualCertificate_sound (w : R → C → ℝ)
    (hc : DualCertificate w) : LoopFree w := by
  exact StiefelRegression.dualCertificate_sound w hc

/-- Theorem 4: shared-price certificates, assuming Background D explicitly. Source-reviewed uncompiled draft. -/
theorem dualCertificate_iff (w : R → C → ℝ) (hduality : AssignmentDuality w) :
    DualCertificate w ↔ LoopFree w := by
  exact StiefelRegression.dualCertificate_iff w hduality

/-- Theorem 5: Boolean selector model iff embedding certificate. Source-reviewed uncompiled draft. -/
theorem indicator_iff_dualCertificate (w : R → C → ℝ) :
    IndicatorCertificate w ↔ DualCertificate w := by
  exact StiefelRegression.indicator_iff_dualCertificate w

/-- Theorem 5: indicator model iff actual expanded Stiefel circuits, under D. Source-reviewed uncompiled draft. -/
theorem indicator_iff_circuit [Nonempty (Matching R C)]
    (w : R → C → ℝ) (hduality : AssignmentDuality w) :
    IndicatorCertificate w ↔ CircuitCondition w := by
  exact StiefelRegression.indicator_iff_circuit w hduality

/-- Theorem 5: exact full indicator regression formulation, under D. Source-reviewed uncompiled draft. -/
theorem regression_iff_indicator [Nonempty (Matching R C)]
    (hduality : ∀ w : R → C → ℝ, AssignmentDuality w)
    (x : I → C → ℝ) (q : ℝ) :
    RegressionFeasible (R := by
  exact StiefelRegression.regression_iff_indicator (R := R) hduality x q

/-- Theorem 5: feasible model is a valid regression upper certificate without D. Source-reviewed uncompiled draft. -/
theorem indicatorRegression_sound [Nonempty (Matching R C)]
    (x : I → C → ℝ) (q : ℝ) (h : IndicatorRegression (R := by
  exact StiefelRegression.indicatorRegression_sound (R := R) x q h

/-- Section 4: nonnegative objective. Source-reviewed uncompiled draft. -/
theorem distance_nonneg [Nonempty C] (x y : C → ℝ) :
    0 ≤ tropicalDistance x y := by
  exact StiefelRegression.distance_nonneg x y

/-- Section 4: row containment and nonempty finite presentation. Source-reviewed uncompiled draft. -/
theorem row_mem_stiefel [Nonempty (Matching R C)] (A : R → C → ℝ) (i₀ : R) :
    InStiefel A (A i₀) := by
  exact StiefelRegression.row_mem_stiefel A i₀

/-- Section 4: constructive nonempty finite-cost feasible set. Source-reviewed uncompiled draft. -/
theorem regression_has_finite_bound [Nonempty R] [Nonempty C]
    [Nonempty (Matching R C)] (x : I → C → ℝ) :
    RegressionFeasible (R := by
  exact StiefelRegression.regression_has_finite_bound (R := R) x

/-- Theorem 5: exact Boolean index-set count. Source-reviewed uncompiled draft. -/
theorem selector_assignment_count (m r e : ℕ) :
    Fintype.card (Fin m → Fin e → Fin r → Fin e → Bool) = 2 ^ (m * e * r * e) := by
  exact StiefelRegression.selector_assignment_count m r e

end StiefelRegressionChallenge
