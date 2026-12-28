import EdgeSpread.Interval

open scoped BigOperators
open MeasureTheory
namespace EdgeSpread

lemma affine_integral (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ => x) μ) (hν : Integrable (fun x : ℝ => x) ν)
    (c a b : ℝ) :
    (∫ z : ℝ × ℝ, c+a*z.1+b*z.2 ∂μ.prod ν) = c+a*mean μ+b*mean ν := by
  have hconst : Integrable (fun _ : ℝ × ℝ => c) (μ.prod ν) := integrable_const c
  have hfirst : Integrable (fun z : ℝ × ℝ => a*z.1) (μ.prod ν) :=
    (hμ.comp_fst ν).const_mul a
  have hsecond : Integrable (fun z : ℝ × ℝ => b*z.2) (μ.prod ν) :=
    (hν.comp_snd μ).const_mul b
  have hfirstSum : Integrable (fun z : ℝ × ℝ => c+a*z.1) (μ.prod ν) := hconst.add hfirst
  rw [integral_add hfirstSum hsecond, integral_add hconst hfirst,
    integral_const_mul, integral_const_mul]
  have hmeanFirst : (∫ z : ℝ × ℝ, z.1 ∂μ.prod ν) = mean μ := by
    simpa only [mean, probReal_univ, one_smul] using
      (integral_fun_fst (μ := μ) (ν := ν) (fun x : ℝ => x))
  have hmeanSecond : (∫ z : ℝ × ℝ, z.2 ∂μ.prod ν) = mean ν := by
    simpa only [mean, probReal_univ, one_smul] using
      (integral_fun_snd (μ := μ) (ν := ν) (fun x : ℝ => x))
  rw [hmeanFirst, hmeanSecond]
  simp

variable {E : Type*} [Fintype E] [DecidableEq E]

lemma edge_integral (c a : E → E → ℝ) (μ : E → Measure ℝ)
    [∀ e, IsProbabilityMeasure (μ e)]
    (hμ : ∀ e, Integrable (fun x : ℝ => x) (μ e)) (e f : E) :
    (∫ z : ℝ × ℝ, edgeDistance c a e f z.1 z.2 ∂(μ e).prod (μ f)) =
      edgeDistance c a e f (mean (μ e)) (mean (μ f)) +
        if e=f then gini (μ e) else 0 := by
  by_cases h : e=f
  · subst f
    simp [edgeDistance,gini]
  · simp only [edgeDistance,h,if_false,add_zero]
    exact affine_integral (μ e) (μ f) (hμ e) (hμ f) _ _ _

/-- Exact compression: means determine all cross-edge terms, and one Gini
summary per edge records exactly the missing within-edge uncertainty. -/
theorem spread_decomposition (c a : E → E → ℝ) (μ : E → Measure ℝ)
    [∀ e, IsProbabilityMeasure (μ e)] (p : E → ℝ)
    (hμ : ∀ e, Integrable (fun x : ℝ => x) (μ e)) :
    spreadDistance c a μ p = meanDistance c a μ p + ∑ e, (p e)^2*gini (μ e) := by
  unfold spreadDistance meanDistance
  simp_rw [edge_integral c a μ hμ, mul_add, Finset.sum_add_distrib]
  congr 1
  simp [mul_ite, pow_two, mul_assoc]

/-- The full integrated EDPL lies in a sharp interval determined by masses
and means alone.  The theorem allows arbitrary Borel edge laws. -/
theorem spread_bounds (c a : E → E → ℝ) (μ : E → Measure ℝ)
    [∀ e, IsProbabilityMeasure (μ e)] (p L : E → ℝ)
    (hL : ∀ e, 0 < L e)
    (hs : ∀ e, ∀ᵐ x ∂μ e, x ∈ Set.Icc 0 (L e)) :
    0 ≤ spreadDistance c a μ p-meanDistance c a μ p ∧
    spreadDistance c a μ p-meanDistance c a μ p ≤ upperCorrection L μ p := by
  rw [spread_decomposition c a μ p (fun e => coordinate_integrable (μ e) (L e) (hs e))]
  simp only [add_sub_cancel_left]
  constructor
  · exact Finset.sum_nonneg fun e _ => mul_nonneg (sq_nonneg _) (gini_nonnegative _)
  · apply Finset.sum_le_sum
    intro e he
    exact mul_le_mul_of_nonneg_left (gini_upper (μ e) (L e) (hL e) (hs e)) (sq_nonneg _)

/-- Simultaneous lower attainment: replace every conditional edge law by the
Dirac mass at its own mean, keeping all mixture weights and coefficients. -/
theorem mean_replacement_attains (c a : E → E → ℝ) (μ : E → Measure ℝ) (p : E → ℝ) :
    spreadDistance c a (fun e => Measure.dirac (mean (μ e))) p = meanDistance c a μ p := by
  letI : ∀ e : E, IsProbabilityMeasure (Measure.dirac (mean (μ e))) := fun _ => inferInstance
  have hi (e : E) : Integrable (fun x : ℝ => x) (Measure.dirac (mean (μ e))) :=
    integrable_dirac (by simp)
  have hd := spread_decomposition c a (fun e => Measure.dirac (mean (μ e))) p hi
  simpa [meanDistance,mean,gini,Measure.dirac_prod_dirac] using hd

/-- Simultaneous upper attainment: replace every law by its mean-preserving
endpoint mixture.  The original finite mixture's upper certificate is exact. -/
theorem endpoint_replacement_attains (c a : E → E → ℝ) (μ : E → Measure ℝ)
    [∀ e, IsProbabilityMeasure (μ e)] (p L : E → ℝ)
    (hL : ∀ e, 0 < L e)
    (hs : ∀ e, ∀ᵐ x ∂μ e, x ∈ Set.Icc 0 (L e)) :
    spreadDistance c a (fun e => endpointLaw (L e) (mean (μ e)/L e)) p =
      meanDistance c a μ p+upperCorrection L μ p := by
  let ν : E → Measure ℝ := fun e => endpointLaw (L e) (mean (μ e)/L e)
  have he (e : E) := upper_attainment (L e) (mean (μ e)) (hL e)
    (mean_mem_interval (μ e) (L e) (hs e))
  letI : ∀ e, IsProbabilityMeasure (ν e) := fun e => (he e).1
  have hsν (e : E) : ∀ᵐ x ∂ν e, x ∈ Set.Icc 0 (L e) := (he e).2.1
  have hmν (e : E) : mean (ν e) = mean (μ e) := (he e).2.2.1
  have hgν (e : E) : gini (ν e) = 2*mean (μ e)*(L e-mean (μ e))/L e :=
    (he e).2.2.2
  change spreadDistance c a ν p = meanDistance c a μ p+upperCorrection L μ p
  rw [spread_decomposition c a ν p (fun e => coordinate_integrable (ν e) (L e) (hsν e))]
  simp only [meanDistance,upperCorrection,hmν,hgν]

/-- Uniform mesh-size certificate for arbitrary nonuniform edge laws. -/
theorem spread_mesh_bound (c a : E → E → ℝ) (μ : E → Measure ℝ)
    [∀ e, IsProbabilityMeasure (μ e)] (p L : E → ℝ) (h : ℝ)
    (hp : ∀ e, 0 ≤ p e) (hpsum : ∑ e, p e = 1)
    (hL : ∀ e, 0 < L e ∧ L e ≤ h)
    (hs : ∀ e, ∀ᵐ x ∂μ e, x ∈ Set.Icc 0 (L e)) :
    spreadDistance c a μ p-meanDistance c a μ p ≤ h/2 := by
  have hb := (spread_bounds c a μ p L (fun e => (hL e).1) hs).2
  have hlocal (e : E) : 2*mean (μ e)*(L e-mean (μ e))/L e ≤ h/2 := by
    apply le_trans ?_ (div_le_div_of_nonneg_right (hL e).2 (by norm_num : (0:ℝ)≤2))
    apply (div_le_iff₀ (hL e).1).2
    nlinarith [sq_nonneg (mean (μ e)-L e/2)]
  have hh : 0 ≤ h := by
    by_contra hn
    have hzero : ∀ e, False := fun e => not_lt_of_ge (le_trans (hL e).1.le (hL e).2) (lt_of_not_ge hn)
    have hz : ∑ e, p e = 0 := Finset.sum_eq_zero fun e _ => False.elim (hzero e)
    linarith
  calc
    _ ≤ upperCorrection L μ p := hb
    _ ≤ ∑ e, p e*(h/2) := by
      apply Finset.sum_le_sum
      intro e he
      have hpe : p e ≤ 1 := by
        rw [← hpsum]
        exact Finset.single_le_sum (fun k _ => hp k) he
      calc
        _ ≤ (p e)^2*(h/2) := mul_le_mul_of_nonneg_left (hlocal e) (sq_nonneg _)
        _ ≤ p e*(h/2) := by
          apply mul_le_mul_of_nonneg_right _ (div_nonneg hh (by norm_num))
          nlinarith [hp e]
    _ = h/2 := by rw [← Finset.sum_mul,hpsum,one_mul]

end EdgeSpread
