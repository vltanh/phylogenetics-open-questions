module

public import DiscoErrors.Model

@[expose] public section

namespace DiscoErrors

open MeasureTheory

private lemma mark_tangent {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z W B : Ω → ℝ) (w b : ℝ)
    (meas : AEMeasurable Z μ) (nonneg : ∀ᵐ ω ∂μ, 0 ≤ Z ω)
    (intW : Integrable W μ) (posW : ∀ᵐ ω ∂μ, 0 ≤ W ω)
    (intB : Integrable B μ) (major : ∀ᵐ ω ∂μ, W ω * Z ω ≤ B ω)
    (hw : 0 < w) (mass : (∫ ω, W ω ∂μ) ≤ w) (budget : (∫ ω, B ω ∂μ) ≤ b) :
    (∫ ω, W ω * (1 - Real.exp (-Z ω)) ∂μ) ≤ w * (1 - Real.exp (-(b / w))) := by
  let t := b / w
  let slope := Real.exp (-t)
  let intercept := 1 - (1 + t) * slope
  have hp : 0 ≤ slope := (Real.exp_pos _).le
  have hq : 0 ≤ intercept := by
    refine sub_nonneg.mpr ?_
    calc
      _ ≤ Real.exp t * slope := mul_le_mul_of_nonneg_right
        (by simpa [add_comm] using Real.add_one_le_exp t) hp
      _ = 1 := by simp [slope, ← Real.exp_add]
  have hf : Integrable (fun ω => W ω * (1 - Real.exp (-Z ω))) μ := by
    apply intW.mono' (intW.aemeasurable.mul
      (aemeasurable_const.sub meas.neg.exp)).aestronglyMeasurable
    filter_upwards [nonneg, posW] with ω hz hx
    have he : 0 ≤ 1 - Real.exp (-Z ω) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz))
    change ‖W ω * (1 - Real.exp (-Z ω))‖ ≤ W ω
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx he)]
    exact mul_le_of_le_one_right hx (sub_le_self _ (Real.exp_pos _).le)
  calc
    _ ≤ ∫ ω, intercept * W ω + slope * B ω ∂μ := by
      apply integral_mono_ae hf ((intW.const_mul intercept).fun_add (intB.const_mul slope))
      filter_upwards [posW, major] with ω hω hb
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t - Z ω)) hp
      rw [show slope * Real.exp (t - Z ω) = Real.exp (-Z ω) by
        rw [show slope = Real.exp (-t) from rfl, ← Real.exp_add]
        congr 1
        ring] at h
      dsimp only [intercept]
      linarith [mul_le_mul_of_nonneg_left h hω, mul_le_mul_of_nonneg_left hb hp]
    _ ≤ intercept * w + slope * b := by
      rw [integral_add (intW.const_mul _) (intB.const_mul _),
        integral_const_mul, integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left mass hq) (mul_le_mul_of_nonneg_left budget hp)
    _ = _ := by
      change (1 - (1 + t) * slope) * w + slope * b = w * (1 - slope)
      have ht : t * w = b := div_mul_cancel₀ b hw.ne'
      linarith [congrArg (fun x => slope * x) ht]

private lemma integrated_budget {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (F : Fin n → Ω → ℝ) (U b : ℝ) (hu : 0 ≤ U)
    (int : ∀ i, Integrable (F i) μ) (bound : ∀ i, (∫ ω, F i ω ∂μ) ≤ b) :
    Integrable (fun ω => U * ∑ i, F i ω) μ ∧
      (∫ ω, U * ∑ i, F i ω ∂μ) ≤ U * n * b := by
  refine ⟨(integrable_finsetSum _ (fun i _ => int i)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => int i), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hu
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)

theorem mark_budget {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (a : Fin n) (N : Fin n → Ω → ℝ)
    (Z : Ω → ℝ) (L U : ℝ) (hu : 0 ≤ U)
    (meas : AEMeasurable Z μ)
    (hazard : ∀ᵐ ω ∂μ, 0 ≤ Z ω ∧ Z ω ≤ U * ∑ x, N x ω)
    (one : ∀ x, ∀ᵐ ω ∂μ, 1 ≤ N x ω)
    (int : ∀ x, Integrable (N x) μ)
    (sqInt : ∀ x, Integrable (fun ω => N x ω ^ 2) μ)
    (mean : ∀ x, (∫ ω, N x ω ∂μ) ≤ Real.exp L)
    (second : ∀ x, (∫ ω, N x ω ^ 2 ∂μ) ≤ 2 * Real.exp L ^ 2 - Real.exp L) :
    let M := Real.exp L
    (∫ ω, (1 + N a ω) * (1 - Real.exp (-Z ω)) ∂μ) ≤
      (1 + M) * (1 - Real.exp (-(2 * U * n * M ^ 2 / (1 + M)))) ∧
    (∫ ω, 1 - Real.exp (-Z ω) ∂μ) ≤ 1 - Real.exp (-(U * n * M)) := by
  intro M
  have hz : ∀ᵐ ω ∂μ, 0 ≤ Z ω := hazard.mono fun _ h => h.1
  constructor
  · let F := fun x ω => N x ω + (N a ω ^ 2 + N x ω ^ 2) / 2
    have hF (x : Fin n) : Integrable (F x) μ :=
      (int x).fun_add (((sqInt a).fun_add (sqInt x)).div_const 2)
    have hf (x : Fin n) : (∫ ω, F x ω ∂μ) ≤ 2 * M ^ 2 := by
      unfold F
      rw [integral_add (int x) (((sqInt a).fun_add (sqInt x)).div_const 2),
        integral_div, integral_add (sqInt a) (sqInt x)]
      dsimp only [M]
      linarith [mean x, second a, second x]
    obtain ⟨hi, hb⟩ := integrated_budget μ F U _ hu hF hf
    have hw : ∀ᵐ ω ∂μ, 0 ≤ 1 + N a ω := (one a).mono fun _ h => by linarith
    apply mark_tangent μ Z _ _ _ _ meas hz ((integrable_const 1).fun_add (int a)) hw hi
    · filter_upwards [hazard, hw] with ω h h'
      apply (mul_le_mul_of_nonneg_left h.2 h').trans
      rw [mul_left_comm, Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hu
      apply Finset.sum_le_sum
      intro i _
      unfold F
      nlinarith [sq_nonneg (N a ω - N i ω)]
    · dsimp only [M]
      positivity
    · rw [integral_add (integrable_const _) (int a), integral_const]
      simpa [M] using mean a
    · exact hb.trans_eq (by ring)
  · obtain ⟨hi, hb⟩ := integrated_budget μ N U _ hu int mean
    have h := mark_tangent μ Z (fun _ => 1) _ 1 _ meas hz (integrable_const _)
      (ae_of_all _ fun _ => zero_le_one) hi
      (hazard.mono fun _ h => by simpa using h.2) zero_lt_one (by simp) hb
    simpa [M] using h

theorem conditional_mark {Ω : Type*} (ℱ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (sub : ℱ ≤ mΩ)
    (A : Set Ω) (measA : MeasurableSet A) (Z W : Ω → ℝ)
    (measW : StronglyMeasurable[ℱ] W) (intW : Integrable W μ)
    (law : μ[A.indicator (fun _ => (1 : ℝ)) | ℱ] =ᵐ[μ] fun ω => 1 - Real.exp (-Z ω)) :
    integralOn μ A W = ∫ ω, W ω * (1 - Real.exp (-Z ω)) ∂μ := by
  have hw : A.indicator W = W * A.indicator (fun _ => (1 : ℝ)) := by
    ext ω
    simp [Set.indicator]
  rw [integralOn, ← integral_indicator measA, hw, ← integral_condExp sub]
  apply integral_congr_ae
  filter_upwards [condExp_mul_of_stronglyMeasurable_left measW
    (hw ▸ intW.indicator measA) ((integrable_const 1).indicator measA), law] with ω hm h
  rw [hm, Pi.mul_apply, h]

theorem mark_probability {Ω : Type*} (ℱ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (sub : ℱ ≤ mΩ)
    (A : Set Ω) (measA : MeasurableSet A) (n : ℕ) (a : Fin n)
    (N : Fin n → Ω → ℝ) (Z : Ω → ℝ) (L U : ℝ) (hu : 0 ≤ U)
    (meas : AEMeasurable Z μ) (measN : StronglyMeasurable[ℱ] (N a))
    (law : μ[A.indicator (fun _ => (1 : ℝ)) | ℱ] =ᵐ[μ] fun ω => 1 - Real.exp (-Z ω))
    (hazard : ∀ᵐ ω ∂μ, 0 ≤ Z ω ∧ Z ω ≤ U * ∑ x, N x ω)
    (one : ∀ x, ∀ᵐ ω ∂μ, 1 ≤ N x ω)
    (int : ∀ x, Integrable (N x) μ)
    (sqInt : ∀ x, Integrable (fun ω => N x ω ^ 2) μ)
    (mean : ∀ x, (∫ ω, N x ω ∂μ) ≤ Real.exp L)
    (second : ∀ x, (∫ ω, N x ω ^ 2 ∂μ) ≤ 2 * Real.exp L ^ 2 - Real.exp L) :
    let M := Real.exp L
    integralOn μ A (fun ω => 1 + N a ω) ≤
      (1 + M) * (1 - Real.exp (-(2 * U * n * M ^ 2 / (1 + M)))) ∧
    (μ A).toReal ≤ 1 - Real.exp (-(U * n * M)) := by
  obtain ⟨weighted, plain⟩ := mark_budget μ n a N Z L U hu meas hazard one int sqInt mean second
  constructor
  · exact (conditional_mark ℱ μ sub A measA Z (fun ω => 1 + N a ω)
      (stronglyMeasurable_const.add measN) ((integrable_const _).fun_add (int a)) law).trans_le
        weighted
  · have h := conditional_mark ℱ μ sub A measA Z (fun _ => 1)
      stronglyMeasurable_const (integrable_const _) law
    simp only [integralOn, setIntegral_const, smul_eq_mul, mul_one, one_mul, measureReal_def] at h
    exact h.trans_le plain

end DiscoErrors
