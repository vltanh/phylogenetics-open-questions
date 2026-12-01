module
public import YuleFit.GeometricIntegrals
@[expose] public noncomputable section
namespace YuleFit
open scoped BigOperators Interval

lemma sum_prob (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) :
    HasSum (prob a θ) 1 := by
  have integ : (∫ u in a..1, u^θ/u) = (1-a^θ)/θ := by
    calc _ = ∫ u in a..1, u^(θ-1) := by
           apply intervalIntegral.integral_congr
           intro u hu
           rw [Set.uIcc_of_le hb.le] at hu
           simpa only [Real.rpow_one] using (Real.rpow_sub (ha.trans_le hu.1) θ 1).symm
         _ = (1-a^θ)/θ := by
           rw [integral_rpow (Or.inl (by linarith : -1<θ-1))]
           simp only [sub_add_cancel,Real.one_rpow]
  have atom : a^(θ+1)=a^θ*a := by rw [Real.rpow_add ha,Real.rpow_one]
  have sum := ((hasSum_geometric_of_lt_one (sub_pos.mpr hb).le
    (by linarith : 1-a<1)).mul_left (a^(θ+1))).add
      ((geometric_integrals a ha hb (fun u => u^θ) (continuous_rpow_on a θ ha)).mul_left θ)
  convert sum using 1
  · rfl
  · rw [integ,atom]
    simp only [sub_sub_cancel]
    field_simp
    ring

lemma prob_singleton (a θ : ℝ) (ha : 0<a) (hθ : 0<θ) :
    prob a θ 0=singleton a θ := by
  simp only [prob,pow_zero,mul_one,singleton]
  rw [integral_rpow (Or.inl (by linarith : -1<θ))]
  simp only [Real.one_rpow]
  field_simp
  ring

lemma integral_moment (a θ : ℝ) (ha : 0<a) (hb : a<1) :
    a^(θ+1)/a^2 + θ*(∫ u in a..1, u^θ/u^2) = meanSize a θ := by
  have atom : a^(θ+1)/a^2=a^(θ-1) := by
    rw [← Real.rpow_two,← Real.rpow_sub ha]
    congr 1
    ring
  have int : (∫ u in a..1, u^θ/u^2) = ∫ u in a..1, u^(θ-2) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hb.le] at hu
    simpa only [Real.rpow_two] using (Real.rpow_sub (ha.trans_le hu.1) θ 2).symm
  rw [atom,int]
  by_cases eq : θ=1
  · subst θ
    simp only [sub_self,Real.rpow_zero,meanSize,ite_true,one_mul]
    have inverse : (∫ u in a..1, u^((1:ℝ)-2)) = -Real.log a := by
      norm_num only [show (1:ℝ)-2 = -1 by norm_num,Real.rpow_neg_one]
      rw [integral_inv_of_pos ha zero_lt_one]
      simp [Real.log_div,ha.ne']
    rw [inverse]
    ring
  · have exponent : θ-2≠-1 := by intro h; apply eq; linarith
    have nozero : (0:ℝ)∉Set.uIcc a 1 := by rw [Set.uIcc_of_le hb.le]; intro h; linarith [h.1]
    rw [integral_rpow (Or.inr ⟨exponent,nozero⟩)]
    simp only [show θ-2+1=θ-1 by ring,Real.one_rpow,meanSize,ite_false,eq]
    have den : θ-1≠0 := sub_ne_zero.mpr eq
    field_simp
    ring

lemma sum_size_prob (a θ : ℝ) (ha : 0<a) (hb : a<1) :
    HasSum (fun k : ℕ => (k+1:ℝ)*prob a θ k) (meanSize a θ) := by
  have sum := ((geometric_succ (1-a) (sub_pos.mpr hb).le
    (by linarith)).mul_left (a^(θ+1))).add
      ((geometric_moment_integrals a ha hb (fun u => u^θ) (continuous_rpow_on a θ ha)).mul_left θ)
  convert sum using 1
  · ext k
    have eq : (∫ u in a..1, (k+1:ℝ)*u^θ*(1-u)^k) =
        (k+1:ℝ)*(∫ u in a..1, u^θ*(1-u)^k) := by
      simpa only [mul_assoc] using intervalIntegral.integral_const_mul (k+1:ℝ) (fun u => u^θ*(1-u)^k)
    rw [eq]
    unfold prob
    ring
  · simpa only [sub_sub_cancel,div_eq_mul_inv,one_mul] using (integral_moment a θ ha hb).symm

/-- Theorem `start`: exact mass, singleton fraction and mean in the original finite-age law. -/
theorem mass_and_moments_core (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) :
    (∑' k,prob a θ k)=1 ∧ prob a θ 0=singleton a θ ∧
    (∑' k : ℕ,(k+1:ℝ)*prob a θ k)=meanSize a θ := by
  exact ⟨(sum_prob a θ ha hb hθ).tsum_eq,prob_singleton a θ ha hθ,(sum_size_prob a θ ha hb).tsum_eq⟩

end YuleFit
