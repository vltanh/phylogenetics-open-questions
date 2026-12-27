module

public import ConfidenceNetworks.Rectangle

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section

namespace ConfidenceNetworks

variable {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}

theorem response_bounded (r : ℝ) (q : Option ℝ) : ‖marginalResponse r q‖ ≤ 1 := by
  cases q with
  | none => simp [marginalResponse]
  | some q =>
    rw [marginalResponse, standardCDF_measure, Real.norm_eq_abs, abs_le]
    have h0 : 0 ≤ (gaussianReal 0 1).real (Set.Iic (q / r)) := measureReal_nonneg
    have h1 : (gaussianReal 0 1).real (Set.Iic (q / r)) ≤ 1 := measureReal_le_one
    constructor <;> linarith

theorem response_strict {r s : ℝ} (hr : 0 < r) (h : r < s) {q : ℝ} (hq : 0 < q) :
    marginalResponse s (some q) < marginalResponse r (some q) :=
  by
    simp only [marginalResponse]
    linarith [cdf_strict (div_lt_div_of_pos_left hq hr h)]

theorem threshold_nonneg (W : Readings n p) (w : Fin n → ℝ) {a : Fin p → ℝ}
    {S : Finset (Fin p)} (hs : S.Nonempty) (ha : ∀ i ∈ S, 0 < a i) (k : Fin (n+1))
    {q : ℝ} (he : threshold W w a S k = some q) : 0 ≤ q := by
  rw [threshold_cut W (fun _ => 0)] at he
  split at he
  · contradiction
  · next hl =>
    rw [← Option.some.inj he]
    exact cut_nonneg _ (fun b => peak_nonneg hs fun j hj =>
      scores_nonneg (ha j hj) _ _ _ _) (lt_of_not_ge hl)

theorem response_integrable {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → Readings n p} (mw : Measurable W)
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (a : Fin p → ℝ)
    {S : Finset (Fin p)} (hs : S.Nonempty) (k : Fin (n+1)) (r : ℝ) :
    Integrable (fun ω => marginalResponse r (threshold (W ω) w a S k)) μ := by
  refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun _ => response_bounded _ _)
  apply Measurable.aestronglyMeasurable
  simp only [threshold_cut _ (fun _ => 0)]
  rcases lt_or_ge k.val n with hl | hl
  · simp only [hl.not_ge, ↓reduceIte, marginalResponse]
    have m : Measurable (fun ω b => peak S (scores (W ω) (fun _ => 0) w a b)) :=
      measurable_pi_iff.mpr fun b => (peak_measurable hs).comp
        (measurable_pi_iff.mp (scores_measurable hw mw (fun _ => 0) a) b)
    exact (measurable_const.mul (cdf_strict.monotone.measurable.comp
      (((cut_measurable hl).comp m).div_const r))).sub measurable_const
  · simp only [hl, ↓reduceIte]
    exact measurable_const

theorem average_strict {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → Readings n p} (mw : Measurable W)
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) {a : Fin p → ℝ}
    {S : Finset (Fin p)} (hs : S.Nonempty) (ha : ∀ i ∈ S, 0 < a i) {α : ℝ}
    (mass : 0 < probability μ α n (fun ω k => ∃ q > 0, threshold (W ω) w a S k = some q))
    {r s : ℝ} (hr : 0 < r) (h : r < s) :
    marginalAverage μ W w a S α s < marginalAverage μ W w a S α r := by
  let F := fun (k : Fin (n+1)) z ω => marginalResponse z (threshold (W ω) w a S k)
  have hi (k z) : Integrable (F k z) μ := response_integrable mw hw a hs _ _
  have hle (k) : F k s ≤ F k r := by
    intro ω
    unfold F
    cases he : threshold (W ω) w a S k with
    | none => exact le_rfl
    | some q =>
      rcases eq_or_lt_of_le (threshold_nonneg (W ω) w hs ha k he) with hq | hq
      · simp [← hq, marginalResponse]
      · exact (response_strict hr h hq).le
  unfold marginalAverage
  refine sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left
    (integral_mono (hi k s) (hi k r) (hle k)) (mass_nonneg _ _)) ?_
  unfold probability at mass
  obtain ⟨k, hk, hmass⟩ := exists_ne_zero_of_sum_ne_zero mass.ne'
  obtain ⟨hm, hp⟩ := mul_ne_zero_iff.mp hmass
  refine ⟨k, hk, mul_lt_mul_of_pos_left ?_ (lt_of_le_of_ne (mass_nonneg _ _) hm.symm)⟩
  change (∫ ω, F k s ω ∂μ) < ∫ ω, F k r ω ∂μ
  rw [← sub_pos, ← integral_sub (hi k r) (hi k s)]
  apply (integral_pos_iff_support_of_nonneg (fun ω => sub_nonneg.mpr (hle k ω))
    ((hi k r).sub (hi k s))).mpr
  refine lt_of_lt_of_le (pos_iff_ne_zero.mpr
    (mt (measureReal_eq_zero_iff (μ := μ)).mpr hp)) (measure_mono ?_)
  rintro ω ⟨q, hq, he⟩
  change F k r ω - F k s ω ≠ 0
  unfold F
  rw [he]
  exact sub_ne_zero.mpr (response_strict hr h hq).ne'

theorem balance_criterion (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Readings n p) (θ a : Fin p → ℝ) («Σ» : Covariance p) (w : Fin n → ℝ)
    (S : Finset (Fin p)) (α : ℝ) (i j : Fin p) (size : 2 ≤ n)
    (hi : i ∈ S) (hj : j ∈ S) (level : 0 < α ∧ α < 1)
    (law : PrecisionGaussian μ W θ «Σ» w) (nonnegative : ∀ k ∈ S, 0 ≤ θ k)
    (positiveScales : ∀ k ∈ S, 0 < a k)
    (interiorMass : 0 < probability μ α n
      (fun ω k => ∃ q > 0, threshold (W ω) w a S k = some q)) :
    probability μ α n (fun ω k => covers (W ω) θ w a S k i) =
      probability μ α n (fun ω k => covers (W ω) θ w a S k j) ↔
        ratio «Σ» a i = ratio «Σ» a j := by
  rw [marginal_formula μ W θ a «Σ» w S α i size hi level law (nonnegative i hi) positiveScales,
    marginal_formula μ W θ a «Σ» w S α j size hj level law (nonnegative j hj) positiveScales]
  have hi' := ratio_pos (law.2.2.2.2.1 i) (positiveScales i hi)
  have hj' := ratio_pos (law.2.2.2.2.1 j) (positiveScales j hj)
  have hs : S.Nonempty := ⟨i, hi⟩
  constructor
  · intro he
    rcases lt_trichotomy (ratio «Σ» a i) (ratio «Σ» a j) with hl | h | hg
    · exact False.elim ((average_strict law.1 law.2.1 hs positiveScales interiorMass hi' hl).ne' he)
    · exact h
    · exact False.elim ((average_strict law.1 law.2.1 hs positiveScales interiorMass hj' hg).ne he)
  · intro h
    rw [h]

end ConfidenceNetworks
