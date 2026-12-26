import AkutsuPseudocount.Defs

/-!
Scalar and finite-alphabet relative-entropy bounds for background smoothing.
-/

noncomputable section

namespace AkutsuPseudocount

open Set
open scoped BigOperators

@[simp] theorem klAtom_zero : klAtom 0 = 1 := by simp [klAtom]
@[simp] theorem klAtom_one : klAtom 1 = 0 := by simp [klAtom]

theorem continuous_klAtom : Continuous klAtom :=
  (Real.continuous_mul_log.sub continuous_id).add continuous_const

theorem hasDerivAt_klAtom {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt klAtom (Real.log x) x := by
  change HasDerivAt (fun y : ℝ => y * Real.log y - y + 1) (Real.log x) x
  simpa only [Pi.sub_apply, id, add_sub_cancel_right] using
    ((Real.hasDerivAt_mul_log hx).sub (hasDerivAt_id x)).add_const (1 : ℝ)

theorem klAtom_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ klAtom x := by
  have h := Real.self_sub_one_le_mul_log hx
  unfold klAtom
  linarith

theorem convexOn_klAtom : ConvexOn ℝ (Ici 0) klAtom := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := Real.convexOn_mul_log.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  unfold klAtom
  nlinarith

theorem dilutionCoeff_nonneg {eps : ℝ} (he : 0 ≤ eps) :
    0 ≤ dilutionCoeff eps := by
  have h := Real.self_sub_one_le_mul_log he
  unfold dilutionCoeff
  linarith

theorem dilutionCoeff_pos {eps : ℝ} (he : 0 ≤ eps) (he1 : eps ≠ 1) :
    0 < dilutionCoeff eps := by
  have h := Real.self_sub_one_lt_mul_log he he1
  unfold dilutionCoeff
  linarith

theorem dilutionCoeff_lt_square {eps : ℝ} (he0 : 0 < eps) (he1 : eps ≠ 1) :
    dilutionCoeff eps < (1 - eps) ^ 2 := by
  have h := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos he0 he1) he0
  unfold dilutionCoeff
  nlinarith

/-- A quantitative coefficient bound, including zero pseudocount mass. -/
theorem dilutionCoeff_sqrt_lower {eps : ℝ} (he : 0 ≤ eps) :
    1 - 2 * Real.sqrt eps ≤ dilutionCoeff eps := by
  by_cases he0 : eps = 0
  · simp [he0, dilutionCoeff]
  have hep : 0 < eps := lt_of_le_of_ne he (Ne.symm he0)
  let r := Real.sqrt eps
  have hr : 0 < r := Real.sqrt_pos.2 hep
  have hrsq : r ^ 2 = eps := Real.sq_sqrt he
  have hlog : Real.log eps = 2 * Real.log r := by
    rw [← hrsq, pow_two, Real.log_mul hr.ne' hr.ne']
    ring
  have h := Real.self_sub_one_le_mul_log hr.le
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * r by positivity)
  have hs := congrArg (fun x : ℝ => x * Real.log r) hrsq
  unfold dilutionCoeff
  rw [hlog]
  nlinarith

/-- One change of curvature, with zeros at 0 and 1 and a horizontal tangent
at 1, forces nonnegativity on the nonnegative half-line. -/
private theorem nonneg_of_one_inflection
    (f g h : ℝ → ℝ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hf : Continuous f)
    (hfg : ∀ x : ℝ, 0 < x → HasDerivAt f (g x) x)
    (hgh : ∀ x : ℝ, 0 < x → HasDerivAt g (h x) x)
    (hleft : ∀ x : ℝ, 0 < x → x ≤ r → h x ≤ 0)
    (hright : ∀ x : ℝ, r ≤ x → 0 ≤ h x)
    (hzero : f 0 = 0) (hone : f 1 = 0) (hflat : HasDerivAt f 0 1) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := by
  have hc : ConvexOn ℝ (Ici r) f := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f' := g) (f'' := h)
      (convex_Ici r) hf.continuousOn
    · intro x hx
      exact (hfg x (lt_of_lt_of_le hr0 (interior_subset hx))).hasDerivWithinAt
    · intro x hx
      exact (hgh x (lt_of_lt_of_le hr0 (interior_subset hx))).hasDerivWithinAt
    · intro x hx
      exact hright x (interior_subset hx)
  have hn : ∀ x : ℝ, r ≤ x → 0 ≤ f x := by
    intro x hx
    rcases lt_trichotomy x 1 with hx1 | hx1 | hx1
    · have hs := hc.slope_le_of_hasDerivAt hx hr1.le hx1 hflat
      have hd : (f 1 - f x) / (1 - x) ≤ 0 := by
        simpa only [slope_def_field] using hs
      have hm := (div_le_iff₀ (sub_pos.mpr hx1)).mp hd
      rw [hone] at hm
      nlinarith
    · simpa [hx1, hone]
    · have hs := hc.le_slope_of_hasDerivAt hr1.le hx hx1 hflat
      have hd : 0 ≤ (f x - f 1) / (x - 1) := by
        simpa only [slope_def_field] using hs
      have hm := (le_div_iff₀ (sub_pos.mpr hx1)).mp hd
      rw [hone] at hm
      nlinarith
  have hcc : ConcaveOn ℝ (Icc 0 r) f := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (f' := g) (f'' := h)
      (convex_Icc 0 r) hf.continuousOn
    · intro x hx
      have hx' : 0 < x ∧ x < r := by simpa only [interior_Icc, mem_Ioo] using hx
      exact (hfg x hx'.1).hasDerivWithinAt
    · intro x hx
      have hx' : 0 < x ∧ x < r := by simpa only [interior_Icc, mem_Ioo] using hx
      exact (hgh x hx'.1).hasDerivWithinAt
    · intro x hx
      have hx' : 0 < x ∧ x < r := by simpa only [interior_Icc, mem_Ioo] using hx
      exact hleft x hx'.1 hx'.2.le
  intro x hx
  by_cases hxr : r ≤ x
  · exact hn x hxr
  have hxr' : x ≤ r := le_of_lt (lt_of_not_ge hxr)
  have ha : 0 ≤ x / r := div_nonneg hx hr0.le
  have hb : x / r ≤ 1 := (div_le_iff₀ hr0).2 (by simpa using hxr')
  have hj := hcc.2 (show (0 : ℝ) ∈ Icc 0 r from ⟨le_rfl, hr0.le⟩)
    (show r ∈ Icc 0 r from ⟨hr0.le, le_rfl⟩) (sub_nonneg.mpr hb) ha
    (show (1 - x / r) + x / r = 1 by ring)
  simp only [smul_eq_mul, hzero, mul_zero, zero_add] at hj
  have hm' : (x / r) * r = x := div_mul_cancel₀ x hr0.ne'
  rw [hm'] at hj
  exact (mul_nonneg ha (hn r le_rfl)).trans hj

private def mixedAtom (eps x : ℝ) : ℝ := eps + (1 - eps) * x

private def scalarDefect (eps x : ℝ) : ℝ :=
  klAtom (mixedAtom eps x) - dilutionCoeff eps * klAtom x

private def scalarSlope (eps x : ℝ) : ℝ :=
  (1 - eps) * Real.log (mixedAtom eps x) - dilutionCoeff eps * Real.log x

private def scalarSecond (eps x : ℝ) : ℝ :=
  (1 - eps) ^ 2 / mixedAtom eps x - dilutionCoeff eps / x

private theorem mixedAtom_pos {eps x : ℝ} (he0 : 0 < eps) (he1 : eps < 1)
    (hx : 0 ≤ x) : 0 < mixedAtom eps x := by
  unfold mixedAtom
  exact add_pos_of_pos_of_nonneg he0 (mul_nonneg (sub_nonneg.mpr he1.le) hx)

private theorem hasDerivAt_mixedAtom (eps x : ℝ) :
    HasDerivAt (mixedAtom eps) (1 - eps) x := by
  change HasDerivAt (fun y : ℝ => eps + (1 - eps) * y) (1 - eps) x
  simpa only [id, mul_one] using ((hasDerivAt_id x).const_mul (1 - eps)).const_add eps

private theorem hasDerivAt_scalarDefect {eps x : ℝ}
    (he0 : 0 < eps) (he1 : eps < 1) (hx : 0 < x) :
    HasDerivAt (scalarDefect eps) (scalarSlope eps x) x := by
  have hy := mixedAtom_pos he0 he1 hx.le
  have hh := ((hasDerivAt_klAtom hy.ne').comp x (hasDerivAt_mixedAtom eps x)).sub
    ((hasDerivAt_klAtom hx.ne').const_mul (dilutionCoeff eps))
  rw [show scalarSlope eps x =
      Real.log (mixedAtom eps x) * (1 - eps) - dilutionCoeff eps * Real.log x by
    unfold scalarSlope
    ring]
  exact hh

private theorem hasDerivAt_scalarSlope {eps x : ℝ}
    (he0 : 0 < eps) (he1 : eps < 1) (hx : 0 < x) :
    HasDerivAt (scalarSlope eps) (scalarSecond eps x) x := by
  have hy := mixedAtom_pos he0 he1 hx.le
  have hh := (((hasDerivAt_mixedAtom eps x).log hy.ne').const_mul (1 - eps)).sub
    ((Real.hasDerivAt_log hx.ne').const_mul (dilutionCoeff eps))
  rw [show scalarSecond eps x =
      (1 - eps) * ((1 - eps) / mixedAtom eps x) - dilutionCoeff eps * x⁻¹ by
    simp only [scalarSecond, div_eq_mul_inv]
    ring]
  exact hh

private theorem scalar_smoothing_lower_strict {eps : ℝ}
    (he0 : 0 < eps) (he1 : eps < 1) (u : ℝ) (hu : 0 ≤ u) :
    dilutionCoeff eps * klAtom u ≤ klAtom (eps + (1 - eps) * u) := by
  let t : ℝ := 1 - eps
  let c : ℝ := dilutionCoeff eps
  let a : ℝ := t * (t - c)
  let r : ℝ := c * eps / a
  have ht0 : 0 < t := sub_pos.mpr he1
  have ht1 : t < 1 := by dsimp [t]; linarith
  have hc0 : 0 < c := dilutionCoeff_pos he0.le he1.ne
  have hc2 : c < t ^ 2 := dilutionCoeff_lt_square he0 he1.ne
  have ht2 : t ^ 2 < t := by
    nlinarith [mul_lt_mul_of_pos_left ht1 ht0]
  have hct : c < t := hc2.trans ht2
  have ha0 : 0 < a := mul_pos ht0 (sub_pos.mpr hct)
  have hr0 : 0 < r := div_pos (mul_pos hc0 he0) ha0
  have heq : eps = 1 - t := by dsimp [t]; ring
  have hr1 : r < 1 := by
    apply (div_lt_iff₀ ha0).2
    change c * eps < 1 * (t * (t - c))
    rw [heq]
    nlinarith
  have har : a * r = c * eps := by
    dsimp [r]
    field_simp [ha0.ne']
  have hsecond (x : ℝ) (hx : 0 < x) :
      scalarSecond eps x = (a * x - c * eps) / (x * mixedAtom eps x) := by
    have hy := mixedAtom_pos he0 he1 hx.le
    change t ^ 2 / mixedAtom eps x - c / x = _
    dsimp [a, mixedAtom, t]
    field_simp [hx.ne', hy.ne'] <;> ring
  have hleft (x : ℝ) (hx : 0 < x) (hxr : x ≤ r) : scalarSecond eps x ≤ 0 := by
    rw [hsecond x hx]
    apply div_nonpos_of_nonpos_of_nonneg
    · have h := mul_le_mul_of_nonneg_left hxr ha0.le
      rw [har] at h
      linarith
    · exact mul_nonneg hx.le (mixedAtom_pos he0 he1 hx.le).le
  have hright (x : ℝ) (hxr : r ≤ x) : 0 ≤ scalarSecond eps x := by
    have hx : 0 < x := hr0.trans_le hxr
    rw [hsecond x hx]
    apply div_nonneg
    · have h := mul_le_mul_of_nonneg_left hxr ha0.le
      rw [har] at h
      linarith
    · exact mul_nonneg hx.le (mixedAtom_pos he0 he1 hx.le).le
  have hcont : Continuous (scalarDefect eps) := by
    unfold scalarDefect mixedAtom
    exact (continuous_klAtom.comp (continuous_const.add (continuous_const.mul continuous_id))).sub
      (continuous_const.mul continuous_klAtom)
  have hzero : scalarDefect eps 0 = 0 := by
    simp [scalarDefect, mixedAtom, klAtom, dilutionCoeff] <;> ring
  have hmone : mixedAtom eps 1 = 1 := by unfold mixedAtom; ring
  have hone : scalarDefect eps 1 = 0 := by simp [scalarDefect, hmone]
  have hsone : scalarSlope eps 1 = 0 := by simp [scalarSlope, hmone]
  have hflat : HasDerivAt (scalarDefect eps) 0 1 := by
    simpa only [hsone] using
      (hasDerivAt_scalarDefect he0 he1 (show (0 : ℝ) < 1 by norm_num))
  have h := nonneg_of_one_inflection (scalarDefect eps) (scalarSlope eps) (scalarSecond eps)
    r hr0 hr1 hcont (fun x hx => hasDerivAt_scalarDefect he0 he1 hx)
    (fun x hx => hasDerivAt_scalarSlope he0 he1 hx) hleft hright hzero hone hflat u hu
  exact sub_nonneg.mp h

/-- The universal multiplicative lower bound, including both smoothing endpoints. -/
theorem scalar_smoothing_lower (eps u : ℝ) (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hu : 0 ≤ u) :
    dilutionCoeff eps * klAtom u ≤ klAtom (eps + (1 - eps) * u) := by
  rcases eq_or_lt_of_le he0 with he | he
  · have he' : eps = 0 := he.symm
    simp [he', dilutionCoeff]
  rcases lt_or_eq_of_le he1 with he' | he'
  · exact scalar_smoothing_lower_strict he he' u hu
  · simp [he', dilutionCoeff]

theorem scalar_smoothing_upper (eps u : ℝ) (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hu : 0 ≤ u) :
    klAtom (eps + (1 - eps) * u) ≤ (1 - eps) * klAtom u := by
  have h := convexOn_klAtom.2 (show u ∈ Ici 0 from hu)
    (show (1 : ℝ) ∈ Ici 0 by norm_num) (sub_nonneg.mpr he1) he0
    (show (1 - eps) + eps = 1 by ring)
  simpa only [smul_eq_mul, mul_one, klAtom_one, mul_zero, add_zero, zero_add, add_comm] using h

/-- The scalar lower coefficient cannot be increased: equality occurs at u=0. -/
theorem scalar_coefficient_optimal (eps d : ℝ)
    (h : ∀ u : ℝ, 0 ≤ u → d * klAtom u ≤ klAtom (eps + (1 - eps) * u)) :
    d ≤ dilutionCoeff eps := by
  have hh := h 0 le_rfl
  simp only [mul_zero, add_zero, klAtom_zero, mul_one] at hh
  unfold klAtom at hh
  unfold dilutionCoeff
  linarith

theorem relativeEntropy_smoothing_bounds {A : Type*} [Fintype A]
    (q p : A → ℝ) (hq : ∀ a, 0 < q a) (hp : ∀ a, 0 ≤ p a)
    (eps : ℝ) (he0 : 0 ≤ eps) (he1 : eps ≤ 1) :
    dilutionCoeff eps * relativeEntropy q p ≤ relativeEntropy q (smooth eps q p) ∧
      relativeEntropy q (smooth eps q p) ≤ (1 - eps) * relativeEntropy q p := by
  have hm (a : A) : smooth eps q p a / q a = eps + (1 - eps) * (p a / q a) := by
    unfold smooth
    field_simp [(hq a).ne'] <;> ring
  constructor
  · unfold relativeEntropy
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    rw [hm]
    calc
      dilutionCoeff eps * (q a * klAtom (p a / q a)) =
          q a * (dilutionCoeff eps * klAtom (p a / q a)) := by ring
      _ ≤ q a * klAtom (eps + (1 - eps) * (p a / q a)) :=
        mul_le_mul_of_nonneg_left
          (scalar_smoothing_lower eps (p a / q a) he0 he1 (div_nonneg (hp a) (hq a).le))
          (hq a).le
  · unfold relativeEntropy
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    rw [hm]
    calc
      q a * klAtom (eps + (1 - eps) * (p a / q a)) ≤
          q a * ((1 - eps) * klAtom (p a / q a)) :=
        mul_le_mul_of_nonneg_left
          (scalar_smoothing_upper eps (p a / q a) he0 he1 (div_nonneg (hp a) (hq a).le))
          (hq a).le
      _ = (1 - eps) * (q a * klAtom (p a / q a)) := by ring

end AkutsuPseudocount

end
