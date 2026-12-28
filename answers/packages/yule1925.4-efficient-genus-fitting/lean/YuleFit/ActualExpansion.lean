module
public import YuleFit.ExponentialLimit
public import YuleFit.InfluenceMoments
@[expose] public noncomputable section
namespace YuleFit
open scoped Topology BigOperators
open Filter

def contrastMap (v : Vec) : (ℝ × ℝ) →L[ℝ] ℝ :=
  v 0 • ContinuousLinearMap.fst ℝ ℝ ℝ+v 1 • ContinuousLinearMap.snd ℝ ℝ ℝ

lemma contrast_map_apply (v : Vec) (x : ℝ × ℝ) : contrastMap v x=v 0*x.1+v 1*x.2 := rfl

lemma influence_empirical_mean (t ρ : ℝ) (v : Vec) {n : ℕ} (w : Fin n → ℕ) :
    emp w (influence t ρ v)=contrastMap v (pairMatrixMap (information t ρ)⁻¹ (sampleMeanScore (t,ρ) w)) := by
  rw [contrast_map_apply,pair_matrix_apply]
  unfold influence rowLinear
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.transpose_apply]
  rw [emp_add,emp_const_mul,emp_const_mul]
  change (((information t ρ)⁻¹ 0 0*v 0+(information t ρ)⁻¹ 1 0*v 1)*emp w (fun k => rateScore t ρ k 0)+
    ((information t ρ)⁻¹ 0 1*v 0+(information t ρ)⁻¹ 1 1*v 1)*emp w (fun k => rateScore t ρ k 1))=
    v 0*((information t ρ)⁻¹ 0 0*emp w (fun k => rateScore t ρ k 0)+(information t ρ)⁻¹ 0 1*emp w (fun k => rateScore t ρ k 1))+
    v 1*((information t ρ)⁻¹ 1 0*emp w (fun k => rateScore t ρ k 0)+(information t ρ)⁻¹ 1 1*emp w (fun k => rateScore t ρ k 1))
  ring

lemma div_sqrt_eq_sqrt_div (n : ℕ) (hn : 0 < n) (S : ℝ) :
    S/Real.sqrt n=Real.sqrt n*(S/(n:ℝ)) := by
  have sn : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  calc
    _ = Real.sqrt n*(S/(Real.sqrt n)^2) := by field_simp [sn.ne'] <;> ring
    _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]

lemma linear_score_as_empirical_mean (t ρ : ℝ) (v : Vec) {n : ℕ} (hn : 0 < n) (w : Fin n → ℕ) :
    linearScore t ρ v w=Real.sqrt n*contrastMap v
      (pairMatrixMap (information t ρ)⁻¹ (sampleMeanScore (t,ρ) w)) := by
  rw [linear_score_influence,div_sqrt_eq_sqrt_div n hn]
  change Real.sqrt n*emp w (influence t ρ v)=_
  rw [influence_empirical_mean]

lemma contrast_linear_expansion_identity (t ρ : ℝ) (v : Vec) {n : ℕ} (hn : 0 < n) (w : Fin n → ℕ) :
    contrastError t ρ v w-linearScore t ρ v w=
      contrastMap v (sqrtSampleScale (fun _ w =>
        estimate w-(t,ρ)-pairMatrixMap (information t ρ)⁻¹ (sampleMeanScore (t,ρ) w)) n w) := by
  rw [linear_score_as_empirical_mean t ρ v hn w]
  simp only [sqrtSampleScale,map_smul,smul_eq_mul,contrast_map_apply]
  change Real.sqrt n*(v 0*((estimate w).1-t)+v 1*((estimate w).2-ρ))-
    Real.sqrt n*(v 0*(pairMatrixMap (information t ρ)⁻¹ (sampleMeanScore (t,ρ) w)).1+
      v 1*(pairMatrixMap (information t ρ)⁻¹ (sampleMeanScore (t,ρ) w)).2)=
    Real.sqrt n*(v 0*((estimate w).1-t-(pairMatrixMap (information t ρ)⁻¹ (sampleMeanScore (t,ρ) w)).1)+
      v 1*((estimate w).2-ρ-(pairMatrixMap (information t ρ)⁻¹ (sampleMeanScore (t,ρ) w)).2))
  ring

lemma actual_contrast_expansion_vanishes (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ) (v : Vec) :
    SampleVanishes t ρ ht hρ (fun _ w => contrastError t ρ v w-linearScore t ρ v w) := by
  apply ((actual_estimate_scaled_vanishes t ρ ht hρ).map_clm (contrastMap v)).congr
  filter_upwards [eventually_ge_atTop 1] with n hn w
  exact (contrast_linear_expansion_identity t ρ v (by omega) w).symm

lemma original_linear_expansion (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ) (v : Vec) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ∑' w : Fin n → ℕ,
      if ε < |contrastError t ρ v w-linearScore t ρ v w| then likelihood t ρ w else 0) atTop (nhds 0) := by
  have representation (n : ℕ) : (sampleLaw t ρ ht hρ n).real
      {w | ε < ‖contrastError t ρ v w-linearScore t ρ v w‖}=
        ∑' w : Fin n → ℕ,if ε < |contrastError t ρ v w-linearScore t ρ v w| then likelihood t ρ w else 0 := by
    rw [sample_event_probability]
    apply tsum_congr
    intro w
    simp only [Set.indicator_apply,Set.mem_setOf_eq,Real.norm_eq_abs]
  simpa only [representation] using actual_contrast_expansion_vanishes t ρ ht hρ v ε hε

end YuleFit
