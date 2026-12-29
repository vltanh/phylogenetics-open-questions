module

public import SpectralRecovery.Integration

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery
noncomputable section
open scoped Classical

open MeasureTheory Set Filter Topology Sequence

variable {f : ℝ → ℝ} {ν : ℝ}

theorem clock_range (hν : 0 < ν) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-ν*t) ∈ Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hν.le) ht)⟩

theorem test_bound (hs : ∀ t < 0, f t = 0) (hν : 0 < ν)
    {φ : ℝ → ℝ} {C : ℝ} (hC : ∀ z ∈ Icc (0:ℝ) 1, ‖φ z‖ ≤ C) (t : ℝ) :
    ‖f t * φ (Real.exp (-ν*t))‖ ≤ ‖f t‖ * C := by
  rcases lt_or_ge t 0 with ht | ht
  · simp [hs t ht]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC _ (clock_range hν ht)) (norm_nonneg _)

theorem test_integrable (hf : Integrable f) (hs : ∀ t < 0, f t = 0) (hν : 0 < ν)
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable (fun t => f t * φ (Real.exp (-ν*t))) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 1) hφ.continuousOn
  have h : Continuous (fun t => φ (Real.exp (-ν*t))) := by fun_prop
  exact (hf.norm.mul_const C).mono'
    (hf.aestronglyMeasurable.mul h.aestronglyMeasurable)
    (ae_of_all _ (test_bound hs hν hC))

theorem polynomial_moments (hf : Integrable f) (hs : ∀ t < 0, f t = 0) (hν : 0 < ν)
    (hm : ∀ k : ℕ, (∫ t, f t * Real.exp (-ν*t)^k) = 0) (p : Polynomial ℝ) :
    (∫ t, f t * p.eval (Real.exp (-ν*t))) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [Polynomial.eval_add, mul_add]
      rw [integral_add (test_integrable hf hs hν p.continuous)
        (test_integrable hf hs hν q.continuous), hp, hq, add_zero]
  | monomial k a =>
      simp only [Polynomial.eval_monomial, mul_left_comm (f _) a]
      rw [integral_const_mul, hm, mul_zero]

/-- `lem:moments` Power moments determine integrals against every continuous test function of the clock contrast by uniform polynomial approximation. -/
theorem continuous_moments (hf : Integrable f) (hs : ∀ t < 0, f t = 0) (hν : 0 < ν)
    (hm : ∀ k : ℕ, (∫ t, f t * Real.exp (-ν*t)^k) = 0)
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    (∫ t, f t * φ (Real.exp (-ν*t))) = 0 := by
  by_contra h
  let M := ∫ t, ‖f t‖
  let d := ‖∫ t, f t * φ (Real.exp (-ν*t))‖
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  have hd : 0 < d := norm_pos_iff.mpr h
  let ε := d / (M+1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 φ hφ.continuousOn ε hε
  have hbound : d ≤ M*ε := by
    have aux := norm_integral_le_of_norm_le (hf.norm.mul_const ε)
      (ae_of_all _ (test_bound hs hν (φ := fun z => p.eval z - φ z)
        (fun z hz => by rw [Real.norm_eq_abs]; exact (hp z hz).le)))
    simp only [mul_sub, integral_mul_const] at aux
    rw [integral_sub (test_integrable hf hs hν p.continuous) (test_integrable hf hs hν hφ),
      polynomial_moments hf hs hν hm p, zero_sub, norm_neg] at aux
    exact aux
  have heq : ε * (M+1) = d := div_mul_cancel₀ _ (by positivity)
  nlinarith

/-- `lem:moments` Continuous tests separate distinct densities at any continuity point. -/
theorem clock_moment_unique (hf : Integrable f) (hs : ∀ t < 0, f t = 0) (hν : 0 < ν)
    (hm : ∀ k : ℕ, (∫ t, f t * Real.exp (-ν*t)^k) = 0)
    {x : ℝ} (hx : ContinuousAt f x) : f x = 0 := by
  by_contra h
  let Z := fun t => Real.exp (-ν*t)
  have hZ : StrictAnti Z := by
    intro a b hab
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hab (neg_lt_zero.mpr hν))
  have hfx : 0 < f x * f x := mul_self_pos.mpr h
  have hne : {t | 0 < f t * f x} ∈ 𝓝 x :=
    continuousAt_const.eventually_lt (hx.mul continuousAt_const) hfx
  obtain ⟨a,b,⟨ha,hb⟩,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hne
  let w := fun z => max 0 (min (z - Z b) (Z a - z))
  let φ := fun z => f x * w z
  let g := fun t => f t * φ (Z t)
  have hφ : Continuous φ := by unfold φ w; fun_prop
  have hg : 0 ≤ g := by
    intro t
    change 0 ≤ f t * (f x * w (Z t))
    rw [← mul_assoc]
    rcases lt_or_ge 0 (w (Z t)) with ht | ht
    · have ht' : 0 < min (Z t - Z b) (Z a - Z t) :=
        (lt_max_iff.mp ht).resolve_left (lt_irrefl _)
      obtain ⟨hlt,hgt⟩ := lt_min_iff.mp ht'
      have hmem : t ∈ Ioo a b :=
        ⟨lt_of_not_ge (fun hl => (sub_pos.mp hgt).not_ge (hZ.antitone hl)), lt_of_not_ge (fun hl => (sub_pos.mp hlt).not_ge (hZ.antitone hl))⟩
      have hft : 0 < f t * f x := hab hmem
      exact (mul_pos hft ht).le
    · rw [le_antisymm ht (le_max_left _ _), mul_zero]
  have hgx : 0 < g x := by
    change 0 < f x * (f x * w (Z x))
    rw [← mul_assoc]
    exact mul_pos hfx (lt_max_of_lt_right
      (lt_min (sub_pos.mpr (hZ hb)) (sub_pos.mpr (hZ ha))))
  have hc : ContinuousAt g x := hx.mul
    (hφ.comp (show Continuous Z by unfold Z; fun_prop)).continuousAt
  have hm' : Function.support g ∈ 𝓝 x := hc.eventually_ne hgx.ne'
  have hg' := (integral_pos_iff_support_of_nonneg hg
    (test_integrable hf hs hν hφ)).mpr (Measure.measure_pos_of_mem_nhds _ hm')
  exact hg'.ne' (continuous_moments hf hs hν hm hφ)

end
end SpectralRecovery
