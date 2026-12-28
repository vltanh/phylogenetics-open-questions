module

public import ConfidenceNetworks.Scores
public import ConfidenceNetworks.Condition

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section

namespace ConfidenceNetworks

variable {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}

theorem rectangle_iff {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (hn : 0 < n)
    (W : Readings n p) {θ a : Fin p → ℝ} {S : Finset (Fin p)} (hs : S.Nonempty)
    (k : Fin (n+1)) (hθ : ∀ j ∈ S, 0 ≤ θ j) (ha : ∀ j ∈ S, 0 < a j) :
    (∀ j ∈ S, covers W θ w a S k j) ↔ accepts (fun b => peak S (scores W θ w a b))
      (peak S (scores W θ w a (base hn))) k := by
  rw [peak_accepts hs]
  exact forall_congr' fun j => forall_congr' fun hj =>
    covers_iff hw hn W S k (hθ j hj) (ha j hj)

theorem rectangle_measurable {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (hn : 0 < n)
    {θ a : Fin p → ℝ} {S : Finset (Fin p)} (hs : S.Nonempty)
    (k : Fin (n+1)) (hθ : ∀ j ∈ S, 0 ≤ θ j) (ha : ∀ j ∈ S, 0 < a j) :
    MeasurableSet {W : Readings n p | ∀ j ∈ S, covers W θ w a S k j} := by
  have m0 : Measurable (fun W : Readings n p => scores W θ w a) :=
    scores_measurable hw measurable_id θ a
  have m : Measurable (fun W : Readings n p => fun b => peak S (scores W θ w a b)) :=
    measurable_pi_iff.mpr fun b => (peak_measurable hs).comp (measurable_pi_iff.mp m0 b)
  simp only [rectangle_iff hw hn _ hs k hθ ha, accepts]
  rcases lt_or_ge k.val n with hl | hl
  · simp only [hl.not_ge, false_or]
    exact measurableSet_le (measurable_pi_iff.mp m (base hn)) ((cut_measurable hl).comp m)
  · simp [hl]

theorem exact_rectangle (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Readings n p) (θ a : Fin p → ℝ) («Σ» : Covariance p) (w : Fin n → ℝ)
    (S : Finset (Fin p)) (α : ℝ) (size : 2 ≤ n) (nonempty : S.Nonempty)
    (level : 0 < α ∧ α < 1) (law : PrecisionGaussian μ W θ «Σ» w)
    (nonnegative : ∀ j ∈ S, 0 ≤ θ j) (positiveScales : ∀ j ∈ S, 0 < a j) :
    probability μ α n (fun ω k => ∀ j ∈ S, covers (W ω) θ w a S k j) = 1 - α := by
  have hn : 0 < n := by omega
  simp only [rectangle_iff law.2.1 hn _ nonempty _ nonnegative positiveScales, peak_accepts nonempty]
  exact peak_coverage (score_sample size law a) nonempty hn
    (fun b j hj => score_atomless size law b (positiveScales j hj))
    (fun ω b j hj => scores_nonneg (positiveScales j hj) (W ω) θ w b) level

theorem marginal_formula (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Readings n p) (θ a : Fin p → ℝ) («Σ» : Covariance p) (w : Fin n → ℝ)
    (S : Finset (Fin p)) (α : ℝ) (j : Fin p) (size : 2 ≤ n) (hj : j ∈ S)
    (_level : 0 < α ∧ α < 1) (law : PrecisionGaussian μ W θ «Σ» w)
    (nonnegative : 0 ≤ θ j) (positiveScales : ∀ k ∈ S, 0 < a k) :
    probability μ α n (fun ω k => covers (W ω) θ w a S k j) =
      marginalAverage μ W w a S α (ratio «Σ» a j) := by
  have hn : 0 < n := by omega
  have hs : S.Nonempty := ⟨j, hj⟩
  have h := positiveScales j hj
  have hpos (ω : Ω) (b : Fin n) : 0 ≤ peak S (scores (W ω) θ w a b) :=
    peak_nonneg hs fun i hi => scores_nonneg (positiveScales i hi) _ _ _ _
  simp only [probability, marginalAverage, covers_iff law.2.1 hn _ S _ nonnegative h,
    threshold_cut _ θ]
  refine sum_congr rfl fun k _ => congrArg (rankMass α k * ·) ?_
  rcases lt_or_ge k.val n with hl | hl
  · change μ.real _ = _
    rw [(score_sample size law a).accept_probability hn hs j hl]
    simp only [hl.not_ge, ↓reduceIte]
    exact integral_congr_ae (ae_of_all _ fun ω =>
      score_cdf size law (base hn) h (cut_nonneg _ (hpos ω) hl))
  · simp [accepts, hl, marginalResponse]

theorem same_data_projection (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Readings n p) (θ a : Fin p → ℝ) («Σ» : Covariance p) (w : Fin n → ℝ)
    (S : Finset (Fin p)) (α : ℝ) (choose : Ω → Fin (n+1) → Finset (Fin p))
    (size : 2 ≤ n) (nonempty : S.Nonempty) (level : 0 < α ∧ α < 1)
    (law : PrecisionGaussian μ W θ «Σ» w) (nonnegative : ∀ j ∈ S, 0 ≤ θ j)
    (positiveScales : ∀ j ∈ S, 0 < a j) (subset : ∀ ω k, choose ω k ⊆ S) :
    1 - α ≤ probability μ α n (fun ω k => ∀ j ∈ choose ω k, covers (W ω) θ w a S k j) := by
  rw [← exact_rectangle μ W θ a «Σ» w S α size nonempty level law nonnegative positiveScales]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (measureReal_mono (fun ω hω j hj => hω j (subset ω k hj))) (mass_nonneg α k)

theorem independent_selection (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Readings n p) (θ a : Fin p → ℝ) («Σ» : Covariance p) (w : Fin n → ℝ)
    (S : Finset (Fin p)) (α : ℝ) (pilot : Set Ω)
    (size : 2 ≤ n) (nonempty : S.Nonempty) (level : 0 < α ∧ α < 1)
    (law : PrecisionGaussian μ W θ «Σ» w) (nonnegative : ∀ j ∈ S, 0 ≤ θ j)
    (positiveScales : ∀ j ∈ S, 0 < a j)
    (independent : ∀ U : Set (Readings n p), MeasurableSet U →
      μ (pilot ∩ W ⁻¹' U) = μ pilot * μ (W ⁻¹' U)) :
    probability μ α n (fun ω k => ω ∈ pilot ∧ ∀ j ∈ S, covers (W ω) θ w a S k j) =
      (μ pilot).toReal * (1 - α) := by
  rw [← exact_rectangle μ W θ a «Σ» w S α size nonempty level law nonnegative positiveScales]
  unfold probability
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hi := independent _ (rectangle_measurable law.2.1 (by omega) nonempty k nonnegative positiveScales)
  simp only [Set.preimage, Set.inter_def, Set.mem_ofPred_eq] at hi
  rw [hi, ENNReal.toReal_mul]
  ring

end ConfidenceNetworks
