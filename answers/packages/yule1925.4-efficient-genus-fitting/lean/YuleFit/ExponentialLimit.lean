module
public import YuleFit.LinearUpdate
@[expose] public noncomputable section
namespace YuleFit
open scoped Topology
open Filter

lemma exponential_correction_local_bound (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ)
    (q h : ℝ × ℝ) (hq : ‖q-(t,ρ)‖ ≤ min t ρ/4) (hh : ‖h‖ ≤ min t ρ/4) :
    ‖exponentialUpdate q h-(q+h)‖ ≤ (2/t+2/ρ)*‖h‖^2 := by
  have mpos : 0 < min t ρ := lt_min ht hρ
  have first : t/2 ≤ q.1 := by
    have h1 : ‖q.1-t‖ ≤ ‖q-(t,ρ)‖ := norm_fst_le (q-(t,ρ))
    have h2 : t-q.1 ≤ ‖q.1-t‖ := by
      rw [Real.norm_eq_abs]
      linarith [neg_le_abs (q.1-t)]
    linarith [min_le_left t ρ]
  have second : ρ/2 ≤ q.2 := by
    have h1 : ‖q.2-ρ‖ ≤ ‖q-(t,ρ)‖ := norm_snd_le (q-(t,ρ))
    have h2 : ρ-q.2 ≤ ‖q.2-ρ‖ := by
      rw [Real.norm_eq_abs]
      linarith [neg_le_abs (q.2-ρ)]
    linarith [min_le_right t ρ]
  have qpos : 0 < q.1 ∧ 0 < q.2 := ⟨(half_pos ht).trans_le first,(half_pos hρ).trans_le second⟩
  have small : ‖h‖ ≤ min q.1 q.2 := le_min
    (by linarith [min_le_left t ρ]) (by linarith [min_le_right t ρ])
  have inv1 : 1/q.1 ≤ 2/t := by
    calc
      _ ≤ 1/(t/2) := one_div_le_one_div_of_le (half_pos ht) first
      _ = _ := by field_simp
  have inv2 : 1/q.2 ≤ 2/ρ := by
    calc
      _ ≤ 1/(ρ/2) := one_div_le_one_div_of_le (half_pos hρ) second
      _ = _ := by field_simp
  exact (exponential_update_quadratic_remainder q h qpos small).trans
    (mul_le_mul_of_nonneg_right (add_le_add inv1 inv2) (sq_nonneg _))

lemma actual_exponential_remainder_scaled_vanishes (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ) :
    SampleVanishes t ρ ht hρ (sqrtSampleScale (fun _ w => estimate w-linearUpdated w)) := by
  let C := 2/t+2/ρ
  have Cpos : 0 < C := by dsimp [C]; positivity
  let h : SampleFunction (ℝ × ℝ) := fun n w => scoringCorrection w
  let δ : SampleFunction (ℝ × ℝ) := fun n w => start w-(t,ρ)
  have hT := (actual_correction_rootn_tight t ρ ht hρ).norm
  have hV := (actual_correction_vanishes t ρ ht hρ).norm
  have boundedProduct : SampleTight t ρ ht hρ (fun n w => C*‖sqrtSampleScale h n w‖) :=
    (SampleTight.const C).smul hT
  have result : SampleVanishes t ρ ht hρ (fun n w => C*‖sqrtSampleScale h n w‖*‖h n w‖) :=
    boundedProduct.smul_vanishes hV
  let good := fun n (w : Fin n → ℕ) => ‖δ n w‖ ≤ min t ρ/4 ∧ ‖h n w‖ ≤ min t ρ/4
  have bad : Tendsto (fun n => (sampleLaw t ρ ht hρ n).real {w | ¬good n w}) atTop (nhds 0) := by
    have both := ((actual_start_consistent t ρ ht hρ).pair (actual_correction_vanishes t ρ ht hρ))
      (min t ρ/4) (by positivity : 0 < min t ρ/4)
    have eq (n : ℕ) : {w : Fin n → ℕ | ¬good n w}=
        {w | min t ρ/4 < ‖(start w-(t,ρ),scoringCorrection w)‖} := by
      ext w
      simp only [good,δ,h,Prod.norm_def,lt_max_iff,Set.mem_setOf_eq,not_and_or,not_le]
    simpa only [eq] using both
  apply result.of_good_event good bad
  exact Eventually.of_forall (fun n w hw => by
    have b := exponential_correction_local_bound t ρ ht hρ (start w) (scoringCorrection w) hw.1 hw.2
    have bound : ‖estimate w-linearUpdated w‖ ≤ C*‖h n w‖^2 := by
      simpa only [estimate_as_exponential_correction,linearUpdated] using b
    simp only [sqrtSampleScale,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ C*(Real.sqrt (n:ℝ)*‖h n w‖)*‖h n w‖)]
    calc
      _ ≤ Real.sqrt (n:ℝ)*(C*‖h n w‖^2) := mul_le_mul_of_nonneg_left bound (Real.sqrt_nonneg _)
      _ = _ := by ring)

/-- The actual exponential one-step estimator has the manuscript's inverse-information linear expansion. -/
lemma actual_estimate_scaled_vanishes (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ) :
    SampleVanishes t ρ ht hρ (sqrtSampleScale (fun _ w =>
      estimate w-(t,ρ)-pairMatrixMap (information t ρ)⁻¹ (sampleMeanScore (t,ρ) w))) := by
  apply ((actual_exponential_remainder_scaled_vanishes t ρ ht hρ).add
    (actual_linear_update_scaled_vanishes t ρ ht hρ)).congr
  exact Eventually.of_forall (fun n w => by
    simp only [sqrtSampleScale,smul_add,smul_sub]
    abel)

end YuleFit
