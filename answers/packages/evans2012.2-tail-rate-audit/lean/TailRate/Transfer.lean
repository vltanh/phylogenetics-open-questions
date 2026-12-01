import TailRate.Defs

open MeasureTheory Filter Set
open scoped BigOperators

namespace TailRate

/-- Paper Lemma 1: integrate a relative density envelope. -/
theorem integral_relative_error {alpha : Type*} [MeasurableSpace alpha]
    (nu : Measure alpha) (f g : alpha → ℝ) (eps : ℝ)
    (hf : Integrable f nu) (hg : Integrable g nu)
    (hpoint : ∀ᵐ y ∂nu, |f y - g y| ≤ eps * g y)
    (hG : 0 < ∫ y, g y ∂nu) :
    |(∫ y, f y ∂nu) / (∫ y, g y ∂nu) - 1| ≤ eps := by
  have hlo : ∀ᵐ y ∂nu, (1 - eps) * g y ≤ f y := by
    filter_upwards [hpoint] with y hy
    have hh := (abs_le.mp hy).1
    nlinarith
  have hhi : ∀ᵐ y ∂nu, f y ≤ (1 + eps) * g y := by
    filter_upwards [hpoint] with y hy
    have hh := (abs_le.mp hy).2
    nlinarith
  have hl := integral_mono_ae (hg.const_mul (1 - eps)) hf hlo
  have hu := integral_mono_ae hf (hg.const_mul (1 + eps)) hhi
  rw [integral_const_mul] at hl hu
  have hl' := (le_div_iff₀ hG).2 hl
  have hu' := (div_le_iff₀ hG).2 hu
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Paper Lemma 2: composition of two relative-error bounds. -/
theorem relative_error_compose (F G A eps delta : ℝ)
    (hG : 0 < G) (hA : 0 < A) (heps : 0 ≤ eps) (hdelta : 0 ≤ delta)
    (hFG : |F / G - 1| ≤ eps) (hGA : |G / A - 1| ≤ delta) :
    |F / A - 1| ≤ eps + delta + eps * delta := by
  have hid : F / A - 1 =
      (F / G - 1) * (G / A - 1) + (F / G - 1) + (G / A - 1) := by
    field_simp [ne_of_gt hG, ne_of_gt hA]
    <;> ring
  rw [hid]
  calc
    |(F/G-1)*(G/A-1)+(F/G-1)+(G/A-1)|
        ≤ |(F/G-1)*(G/A-1)+(F/G-1)| + |G/A-1| := abs_add_le _ _
    _ ≤ |(F/G-1)*(G/A-1)| + |F/G-1| + |G/A-1| :=
      add_le_add_right (abs_add_le _ _) _
    _ = |F/G-1| * |G/A-1| + |F/G-1| + |G/A-1| := by rw [abs_mul]
    _ ≤ eps + delta + eps * delta := by
      have hm := mul_le_mul hFG hGA (abs_nonneg (G/A-1)) heps
      linarith

private theorem rate_algebra (C lam x : ℝ) (hC : 0 ≤ C)
    (hlam : 0 ≤ lam) (hx : 1 ≤ x) :
    C / Real.sqrt x + lam / x + (C / Real.sqrt x) * (lam / x)
      ≤ (C + lam + C * lam) / Real.sqrt x := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hspos : 0 < Real.sqrt x := Real.sqrt_pos.2 hxpos
  have hsone : 1 ≤ Real.sqrt x := by
    simpa using Real.sqrt_le_sqrt hx
  have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hxpos.le
  have hsx : Real.sqrt x ≤ x := by nlinarith
  have hl1 : lam / x ≤ lam / Real.sqrt x :=
    div_le_div_of_nonneg_left hlam hspos hsx
  have hl2 : lam / x ≤ lam := by
    apply (div_le_iff₀ hxpos).2
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hl2 (div_nonneg hC hspos.le)
  calc
    _ ≤ C / Real.sqrt x + lam / Real.sqrt x + (C / Real.sqrt x) * lam := by
      linarith
    _ = _ := by ring

/-- Paper Theorem 3: a fully explicit transfer of the cited density rate. -/
theorem tail_rate (f g : ℝ → ℝ) (A C lam x : ℝ)
    (hC : 0 ≤ C) (hlam : 0 ≤ lam) (hx : 1 ≤ x)
    (h : TailInputs f g A C lam x) :
    |tailIntegral f x / A - 1| ≤ (C + lam + C * lam) / Real.sqrt x := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hspos : 0 < Real.sqrt x := Real.sqrt_pos.2 hxpos
  have hp : ∀ᵐ y ∂(volume.restrict (Ici x)),
      |f y - g y| ≤ (C / Real.sqrt x) * g y := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    have hxy : x ≤ y := hy
    have hcoef : C / Real.sqrt y ≤ C / Real.sqrt x :=
      div_le_div_of_nonneg_left hC hspos (Real.sqrt_le_sqrt hxy)
    exact (h.density_error y hxy).trans
      (mul_le_mul_of_nonneg_right hcoef (h.g_nonneg y hxy))
  have hfg := integral_relative_error (volume.restrict (Ici x)) f g
    (C / Real.sqrt x) h.f_integrable h.g_integrable hp h.reference_positive
  change |tailIntegral f x / tailIntegral g x - 1| ≤ C / Real.sqrt x at hfg
  have hc := relative_error_compose (tailIntegral f x) (tailIntegral g x) A
    (C / Real.sqrt x) (lam / x) h.reference_positive h.leading_positive
    (div_nonneg hC hspos.le) (div_nonneg hlam hxpos.le) hfg h.reference_error
  exact hc.trans (rate_algebra C lam x hC hlam hx)

/-- Paper Corollary 4: the quantified eventual bound underlying O(x^(-1/2)). -/
theorem eventual_tail_rate (f g A : ℝ → ℝ) (C lam x0 : ℝ)
    (hC : 0 ≤ C) (hlam : 0 ≤ lam)
    (h : ∀ x, x0 ≤ x → TailInputs f g (A x) C lam x) :
    ∀ᶠ x in atTop,
      |tailIntegral f x / A x - 1| ≤ (C + lam + C * lam) / Real.sqrt x := by
  filter_upwards [eventually_ge_atTop (max x0 1)] with x hx
  exact tail_rate f g (A x) C lam x hC hlam
    ((le_max_right x0 1).trans hx) (h x ((le_max_left x0 1).trans hx))

end TailRate
