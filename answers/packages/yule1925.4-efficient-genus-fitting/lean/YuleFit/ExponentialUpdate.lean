module
public import YuleFit.ScoreModelGeometry
@[expose] public noncomputable section
namespace YuleFit
open Matrix

def exponentialUpdate (q v : ℝ × ℝ) : ℝ × ℝ :=
  (q.1*Real.exp (v.1/q.1),q.2*Real.exp (v.2/q.2))

lemma one_step_matrix (t ρ : ℝ) (I : Mat) (s h : ℝ) (symmetric : I 1 0=I 0 1) :
    oneStep t ρ (I 0 0) (I 0 1) (I 1 1) s h=
      exponentialUpdate (t,ρ) (((I⁻¹ *ᵥ ![s,h]) 0),((I⁻¹ *ᵥ ![s,h]) 1)) := by
  rw [Matrix.inv_def,Matrix.adjugate_fin_two]
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.tail_cons,
    Ring.inverse_eq_inv,Matrix.det_fin_two,symmetric]
  apply Prod.ext <;> dsimp [oneStep,exponentialUpdate]
  · congr 2
    ring
  · congr 2
    ring

lemma real_exp_quadratic_remainder (x : ℝ) (hx : |x|≤1) : |Real.exp x-1-x|≤|x|^2 := by
  have bound := Complex.norm_exp_sub_one_sub_id_le (x := (x:ℂ)) (by simpa using hx)
  have cast : ((Real.exp x-1-x : ℝ):ℂ)=Complex.exp (x:ℂ)-1-(x:ℂ) := by
    push_cast
    rfl
  rw [← cast] at bound
  simpa only [Complex.norm_real,Real.norm_eq_abs] using bound

lemma scalar_exponential_update_remainder (t v : ℝ) (ht : 0<t) (hv : |v|≤t) :
    |t*Real.exp (v/t)-t-v|≤v^2/t := by
  have small : |v/t|≤1 := by rw [abs_div,abs_of_pos ht]; exact (div_le_one ht).mpr hv
  have bound := real_exp_quadratic_remainder (v/t) small
  have factor : t*Real.exp (v/t)-t-v=t*(Real.exp (v/t)-1-v/t) := by field_simp <;> ring
  rw [factor,abs_mul,abs_of_pos ht]
  calc
    _ ≤ t*|v/t|^2 := mul_le_mul_of_nonneg_left bound ht.le
    _ = _ := by rw [abs_div,abs_of_pos ht,div_pow,sq_abs]; field_simp [ht.ne'] <;> ring

lemma estimate_as_exponential_update {n : ℕ} (w : Fin n → ℕ) :
    estimate w=exponentialUpdate (start w)
      ((((information (start w).1 (start w).2)⁻¹ *ᵥ
        ![emp w (fun k => rateScore (start w).1 (start w).2 k 0),
          emp w (fun k => rateScore (start w).1 (start w).2 k 1)]) 0),
       (((information (start w).1 (start w).2)⁻¹ *ᵥ
        ![emp w (fun k => rateScore (start w).1 (start w).2 k 0),
          emp w (fun k => rateScore (start w).1 (start w).2 k 1)]) 1)) := by
  have symmetric : information (start w).1 (start w).2 1 0=information (start w).1 (start w).2 0 1 :=
    congrArg (fun M : Mat => M 0 1) (information_transpose (start w).1 (start w).2)
  exact one_step_matrix _ _ _ _ _ symmetric

lemma exponential_update_quadratic_remainder (q v : ℝ × ℝ) (hq : 0<q.1 ∧ 0<q.2)
    (hv : ‖v‖≤ min q.1 q.2) :
    ‖exponentialUpdate q v-(q+v)‖≤(1/q.1+1/q.2)*‖v‖^2 := by
  have first : |v.1|≤q.1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le v).trans (hv.trans (min_le_left _ _))
  have second : |v.2|≤q.2 := by
    rw [← Real.norm_eq_abs]
    exact (norm_snd_le v).trans (hv.trans (min_le_right _ _))
  have b1 := scalar_exponential_update_remainder q.1 v.1 hq.1 first
  have b2 := scalar_exponential_update_remainder q.2 v.2 hq.2 second
  have v1 : v.1^2≤‖v‖^2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le v) 2
  have v2 : v.2^2≤‖v‖^2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le v) 2
  rw [Prod.norm_def]
  change max |q.1*Real.exp (v.1/q.1)-(q.1+v.1)| |q.2*Real.exp (v.2/q.2)-(q.2+v.2)|≤_
  apply max_le
  · calc
      _ = |q.1*Real.exp (v.1/q.1)-q.1-v.1| := by congr 1 <;> ring
      _ ≤ v.1^2/q.1 := b1
      _ ≤ ‖v‖^2/q.1 := div_le_div_of_nonneg_right v1 hq.1.le
      _ = (1/q.1)*‖v‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by linarith [one_div_nonneg.mpr hq.2.le]) (sq_nonneg ‖v‖)
  · calc
      _ = |q.2*Real.exp (v.2/q.2)-q.2-v.2| := by congr 1 <;> ring
      _ ≤ v.2^2/q.2 := b2
      _ ≤ ‖v‖^2/q.2 := div_le_div_of_nonneg_right v2 hq.2.le
      _ = (1/q.2)*‖v‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by linarith [one_div_nonneg.mpr hq.1.le]) (sq_nonneg ‖v‖)

end YuleFit
