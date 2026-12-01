import StiefelRegression.Sparse

namespace StiefelRegressionChallenge
open StiefelRegression

variable {R C I : Type*} [Fintype R] [Fintype C] [Fintype I]

/-- Lemma 1: concrete alternating reachable-row switch. Kernel-checked target; background boundaries are documented in README. -/
theorem alternating_switch (w : R → C → ℝ) (f g : Matching R C)
    (i₀ : R) (hnot : ¬ Uses f (g i₀)) :
    ∃ f' g' : Matching R C,
      Within f f' (g i₀) ∧ Uses f' (g i₀) ∧
        weight w f' + weight w g' = weight w f + weight w g := by
  exact StiefelRegression.alternating_switch w f g i₀ hnot

/-- Proposition 2: expanded Stiefel circuits iff covering maximum assignments. Kernel-checked target; background boundaries are documented in README. -/
theorem circuit_iff_loopFree [Nonempty (Matching R C)] (w : R → C → ℝ) :
    CircuitCondition w ↔ LoopFree w := by
  exact StiefelRegression.circuit_iff_loopFree w

/-- Section 2: assignment weight after subtracting fitted coordinates. Kernel-checked target; background boundaries are documented in README. -/
theorem shifted_weight (A : R → C → ℝ) (y : C → ℝ) (f : Matching R C) :
    weight (shifted A y) f = weight A f - ∑ i, y (f i) := by
  exact StiefelRegression.shifted_weight A y f

/-- Equation (2): common offset for expanded maximal-minor terms. Kernel-checked target; background boundaries are documented in README. -/
theorem circuit_term_shift (A : R → C → ℝ) (y : C → ℝ)
    (f : Matching R C) (j : C) (total : ℝ)
    (hs : (∑ i, y (f i)) + y j = total) :
    weight A f + y j = weight (shifted A y) f + total := by
  exact StiefelRegression.circuit_term_shift A y f j total hs

/-- Theorem 3: exact tropical-distance epigraph. Kernel-checked target; background boundaries are documented in README. -/
theorem lossBound_iff_distance_le [Nonempty C] (x y : C → ℝ) (t : ℝ) :
    LossBound x y t ↔ tropicalDistance x y ≤ t := by
  exact StiefelRegression.lossBound_iff_distance_le x y t

/-- Theorem 3: total-distance sublevel equals epigraph sublevel. Kernel-checked target; background boundaries are documented in README. -/
theorem regression_iff_distance [Nonempty C] (x : I → C → ℝ) (q : ℝ) :
    RegressionFeasible (R := R) x q ↔ DistanceRegression (R := R) x q := by
  exact StiefelRegression.regression_iff_distance (R := R) x q

/-- Theorem 3: exact finite matching-branch reduction. Kernel-checked target; background boundaries are documented in README. -/
theorem regression_iff_branch [Nonempty (Matching R C)]
    (x : I → C → ℝ) (q : ℝ) :
    RegressionFeasible (R := R) x q ↔ BranchFeasible (R := R) x q := by
  exact StiefelRegression.regression_iff_branch (R := R) x q

/-- Section 4, eq:weak: rectangular assignment weak duality. Kernel-checked target; background boundaries are documented in README. -/
theorem weak_duality (w : R → C → ℝ) (a : R → ℝ) (b : C → ℝ)
    (hd : DualFeasible w a b) (f : Matching R C) :
    weight w f ≤ DualValue a b := by
  exact StiefelRegression.weak_duality w a b hd f

/-- Theorem 4: certificate soundness, without strong-duality hypothesis. Kernel-checked target; background boundaries are documented in README. -/
theorem dualCertificate_sound (w : R → C → ℝ)
    (hc : DualCertificate w) : LoopFree w := by
  exact StiefelRegression.dualCertificate_sound w hc

/-- Theorem 4: shared-price certificates, assuming Background D explicitly. Kernel-checked target; background boundaries are documented in README. -/
theorem dualCertificate_iff (w : R → C → ℝ) (hduality : AssignmentDuality w) :
    DualCertificate w ↔ LoopFree w := by
  exact StiefelRegression.dualCertificate_iff w hduality

/-- Theorem 5: Boolean selector model iff embedding certificate. Kernel-checked target; background boundaries are documented in README. -/
theorem indicator_iff_dualCertificate (w : R → C → ℝ) :
    IndicatorCertificate w ↔ DualCertificate w := by
  exact StiefelRegression.indicator_iff_dualCertificate w

/-- Theorem 5: indicator model iff actual expanded Stiefel circuits, under D. Kernel-checked target; background boundaries are documented in README. -/
theorem indicator_iff_circuit [Nonempty (Matching R C)]
    (w : R → C → ℝ) (hduality : AssignmentDuality w) :
    IndicatorCertificate w ↔ CircuitCondition w := by
  exact StiefelRegression.indicator_iff_circuit w hduality

/-- Theorem 5: exact full indicator regression formulation, under D. Kernel-checked target; background boundaries are documented in README. -/
theorem regression_iff_indicator [Nonempty (Matching R C)]
    (hduality : ∀ w : R → C → ℝ, AssignmentDuality w)
    (x : I → C → ℝ) (q : ℝ) :
    RegressionFeasible (R := R) x q ↔ IndicatorRegression (R := R) x q := by
  exact StiefelRegression.regression_iff_indicator (R := R) hduality x q

/-- Theorem 5: feasible model is a valid regression upper certificate without D. Kernel-checked target; background boundaries are documented in README. -/
theorem indicatorRegression_sound [Nonempty (Matching R C)]
    (x : I → C → ℝ) (q : ℝ) (h : IndicatorRegression (R := R) x q) :
    RegressionFeasible (R := R) x q := by
  exact StiefelRegression.indicatorRegression_sound (R := R) x q h

/-- Section 4: nonnegative objective. Kernel-checked target; background boundaries are documented in README. -/
theorem distance_nonneg [Nonempty C] (x y : C → ℝ) :
    0 ≤ tropicalDistance x y := by
  exact StiefelRegression.distance_nonneg x y

/-- Section 4: row containment and nonempty finite presentation. Kernel-checked target; background boundaries are documented in README. -/
theorem row_mem_stiefel [Nonempty (Matching R C)] (A : R → C → ℝ) (i₀ : R) :
    InStiefel A (A i₀) := by
  exact StiefelRegression.row_mem_stiefel A i₀

/-- Section 4: constructive nonempty finite-cost feasible set. Kernel-checked target; background boundaries are documented in README. -/
theorem regression_has_finite_bound [Nonempty R] [Nonempty C]
    [Nonempty (Matching R C)] (x : I → C → ℝ) :
    RegressionFeasible (R := R) x (∑ i, tropicalDistance (x i) (fun _ => 0)) := by
  exact StiefelRegression.regression_has_finite_bound (R := R) x

/-- Theorem 5: exact Boolean index-set count. Kernel-checked target; background boundaries are documented in README. -/
theorem selector_assignment_count (m r e : ℕ) :
    Fintype.card (Fin m → Fin e → Fin r → Fin e → Bool) = 2 ^ (m * e * r * e) := by
  exact StiefelRegression.selector_assignment_count m r e

/-- Section 5: alternating switching preserves sparse support. Kernel-checked target; background boundaries are documented in README. -/
theorem alternating_switch_supported (support : R → C → Prop)
    (w : R → C → ℝ) (f g : Matching R C)
    (hf : Supported support f) (hg : Supported support g)
    (i₀ : R) (hnot : ¬ Uses f (g i₀)) :
    ∃ f' g' : Matching R C,
      Supported support f' ∧ Supported support g' ∧
      Within f f' (g i₀) ∧ Uses f' (g i₀) ∧
        weight w f' + weight w g' = weight w f + weight w g := by
  exact StiefelRegression.alternating_switch_supported support w f g hf hg i₀ hnot

/-- Section 5: sparse expanded circuits iff covering supported maximum assignments. Kernel-checked target; background boundaries are documented in README. -/
theorem sparse_circuit_iff_loopFree (support : R → C → Prop)
    (w : R → C → ℝ) (f₀ : Matching R C) (hf₀ : Supported support f₀) :
    SparseCircuitCondition support w ↔ SparseLoopFree support w := by
  exact StiefelRegression.sparse_circuit_iff_loopFree support w f₀ hf₀

/-- Theorem 6: supported assignment weights are unchanged. Kernel-checked target; background boundaries are documented in README. -/
theorem completion_supported_weight (support : R → C → Prop)
    (A : R → C → ℝ) (y : C → ℝ) (T : ℝ)
    (f : Matching R C) (hf : Supported support f) :
    weight (shifted (completePresentation support A T) y) f =
      weight (shifted A y) f := by
  exact StiefelRegression.completion_supported_weight support A y T f hf

/-- Theorem 6: every new assignment loses strictly on the entire box. Kernel-checked target; background boundaries are documented in README. -/
theorem completion_new_assignment_loses (support : R → C → Prop)
    (A : R → C → ℝ) (y : C → ℝ) (K B : ℝ)
    (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hA : ∀ i j, |A i j| ≤ K) (hy : ∀ j, |y j| ≤ B)
    (f₀ g : Matching R C) (hf₀ : Supported support f₀)
    (hg : ¬ Supported support g) :
    weight (shifted (completePresentation support A (truncationLevel R K B)) y) g <
      weight (shifted (completePresentation support A (truncationLevel R K B)) y) f₀ := by
  exact StiefelRegression.completion_new_assignment_loses support A y K B hK hB hA hy f₀ g hf₀ hg

/-- Theorem 6: exact equality of maximum-assignment families on the box. Kernel-checked target; background boundaries are documented in README. -/
theorem completion_maximum_iff (support : R → C → Prop)
    (A : R → C → ℝ) (y : C → ℝ) (K B : ℝ)
    (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hA : ∀ i j, |A i j| ≤ K) (hy : ∀ j, |y j| ≤ B)
    (f₀ : Matching R C) (hf₀ : Supported support f₀) (f : Matching R C) :
    IsMaximum (shifted (completePresentation support A (truncationLevel R K B)) y) f ↔
      Supported support f ∧ SparseMaximum support (shifted A y) f := by
  exact StiefelRegression.completion_maximum_iff support A y K B hK hB hA hy f₀ hf₀ f

/-- Theorem 6: exact equality of sparse and completed loci on the box. Kernel-checked target; background boundaries are documented in README. -/
theorem completion_locus_iff (support : R → C → Prop)
    (A : R → C → ℝ) (y : C → ℝ) (K B : ℝ)
    (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hA : ∀ i j, |A i j| ≤ K) (hy : ∀ j, |y j| ≤ B)
    (f₀ : Matching R C) (hf₀ : Supported support f₀) :
    InStiefel (completePresentation support A (truncationLevel R K B)) y ↔
      SparseInStiefel support A y := by
  exact StiefelRegression.completion_locus_iff support A y K B hK hB hA hy f₀ hf₀

/-- Theorem 7: one explicit completion preserves all fitted points. Kernel-checked target; background boundaries are documented in README. -/
theorem finite_sample_completion (support : R → C → Prop)
    (A : R → C → ℝ) (f₀ : Matching R C) (hf₀ : Supported support f₀)
    (y : I → C → ℝ) (hy : ∀ i, SparseInStiefel support A (y i)) :
    ∀ i, InStiefel
      (completePresentation support A (truncationLevel R (matrixBound A) (pointsBound y)))
      (y i) := by
  exact StiefelRegression.finite_sample_completion support A f₀ hf₀ y hy

/-- Theorem 7: sparse and finite loss sublevels coincide. Kernel-checked target; background boundaries are documented in README. -/
theorem sparse_regression_iff_finite [Nonempty C] [Nonempty (Matching R C)]
    (x : I → C → ℝ) (q : ℝ) :
    SparseDistanceRegression (R := R) x q ↔ DistanceRegression (R := R) x q := by
  exact StiefelRegression.sparse_regression_iff_finite (R := R) x q

/-- Theorem 7: full extended-entry problem equals indicator model under D. Kernel-checked target; background boundaries are documented in README. -/
theorem sparse_regression_iff_indicator [Nonempty C] [Nonempty (Matching R C)]
    (hduality : ∀ w : R → C → ℝ, AssignmentDuality w)
    (x : I → C → ℝ) (q : ℝ) :
    SparseDistanceRegression (R := R) x q ↔ IndicatorRegression (R := R) x q := by
  exact StiefelRegression.sparse_regression_iff_indicator (R := R) hduality x q

end StiefelRegressionChallenge
