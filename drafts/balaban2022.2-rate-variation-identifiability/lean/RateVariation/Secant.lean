module

public import Mathlib

@[expose] public section

/-!
# A strict comparison of entropy secants

The derivative of `x * log x` is concave.  Consequently its secant slope
increases when an interval is contracted toward its centre.  The proof below
uses only first derivatives: an auxiliary gap has a strictly decreasing
derivative and vanishes at both endpoints of its domain.

Source-reviewed draft. No Lean elaboration or kernel check has been run.
-/

namespace RateVariation

open Set

noncomputable def entropySecant (A B : ℝ) : ℝ :=
  (B * Real.log B - A * Real.log A) / (B - A)

private noncomputable def secantGap (C x : ℝ) : ℝ :=
  (C - 1) * ((C + 1 - x) * Real.log (C + 1 - x) - x * Real.log x) -
    (C + 1 - 2 * x) * (C * Real.log C)

private theorem secantGap_continuous (C : ℝ) : Continuous (secantGap C) := by
  have h₁ : Continuous (fun x : ℝ => C + 1 - x) :=
    continuous_const.sub continuous_id
  have h₂ : Continuous (fun x : ℝ => C + 1 - 2 * x) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  exact (((Real.continuous_mul_log.comp h₁).sub
    Real.continuous_mul_log).const_mul (C - 1)).sub (h₂.mul_const (C * Real.log C))

private theorem secantGap_hasDerivAt (C x : ℝ) (hx : 0 < x)
    (hy : 0 < C + 1 - x) :
    HasDerivAt (secantGap C)
      (-(C - 1) * (Real.log (C + 1 - x) + Real.log x + 2) +
        2 * C * Real.log C) x := by
  have h₁ : HasDerivAt (fun y : ℝ => C + 1 - y) (-1) x :=
    (hasDerivAt_id x).const_sub (C + 1)
  have h₂ := (Real.hasDerivAt_mul_log hy.ne').comp x h₁
  have h₃ := Real.hasDerivAt_mul_log hx.ne'
  have h₄ := ((hasDerivAt_id x).const_mul (2 : ℝ)).const_sub (C + 1)
  convert ((h₂.sub h₃).const_mul (C - 1)).sub
    (h₄.mul_const (C * Real.log C)) using 1
  all_goals
    first
    | funext y
      simp only [secantGap, Pi.sub_apply, Function.comp_apply, id_eq, add_comm C 1] <;> ring
    | ring

private theorem secantGap_strictConcave (C : ℝ) (hC : 1 < C) :
    StrictConcaveOn ℝ (Icc 1 ((C + 1) / 2)) (secantGap C) := by
  have hanti : StrictAntiOn (deriv (secantGap C))
      (interior (Icc 1 ((C + 1) / 2))) := by
    intro x hx y hy hxy
    have hx' : x ∈ Ioo 1 ((C + 1) / 2) := by simpa only [interior_Icc] using hx
    have hy' : y ∈ Ioo 1 ((C + 1) / 2) := by simpa only [interior_Icc] using hy
    have hx0 : 0 < x := by linarith [hx'.1]
    have hy0 : 0 < y := by linarith [hy'.1]
    have hxC : 0 < C + 1 - x := by linarith [hx'.2]
    have hyC : 0 < C + 1 - y := by linarith [hy'.2]
    have hsum : 0 < C + 1 - x - y := by linarith [hy'.2]
    have hprod : x * (C + 1 - x) < y * (C + 1 - y) := by
      nlinarith [mul_pos (sub_pos.mpr hxy) hsum]
    have hlog := Real.log_lt_log (mul_pos hx0 hxC) hprod
    rw [Real.log_mul hx0.ne' hxC.ne', Real.log_mul hy0.ne' hyC.ne'] at hlog
    have hmul := mul_lt_mul_of_pos_left hlog (show 0 < C - 1 by linarith)
    rw [(secantGap_hasDerivAt C y hy0 hyC).deriv,
      (secantGap_hasDerivAt C x hx0 hxC).deriv]
    nlinarith only [hmul]
  exact hanti.strictConcaveOn_of_deriv (convex_Icc _ _)
    (secantGap_continuous C).continuousOn

private theorem secantGap_left (C : ℝ) : secantGap C 1 = 0 := by
  simp only [secantGap, add_sub_cancel_right, Real.log_one, mul_zero, sub_zero]
  ring

private theorem secantGap_midpoint (C : ℝ) : secantGap C ((C + 1) / 2) = 0 := by
  have heq : C + 1 - (C + 1) / 2 = (C + 1) / 2 := by ring
  unfold secantGap
  rw [heq]
  ring

/-- With a common midpoint, an interior contracted interval has strictly
larger `x log x` secant than the interval whose left endpoint is one. -/
theorem entropySecant_equal_center {A B : ℝ} (hA : 1 < A) (hAB : A < B) :
    entropySecant 1 (A + B - 1) < entropySecant A B := by
  let C : ℝ := A + B - 1
  have hC : 1 < C := by dsimp [C]; linarith
  have hmid : 1 < (C + 1) / 2 := by linarith
  have hAi : A ∈ Ioo 1 ((C + 1) / 2) := by
    constructor
    · exact hA
    · dsimp [C]; linarith
  have hgap := (secantGap_strictConcave C hC).lt_on_openSegment
    (show (1 : ℝ) ∈ Icc 1 ((C + 1) / 2) from ⟨le_rfl, hmid.le⟩)
    (show (C + 1) / 2 ∈ Icc 1 ((C + 1) / 2) from ⟨hmid.le, le_rfl⟩)
    hmid.ne (Ioo_subset_openSegment hAi)
  rw [secantGap_left, secantGap_midpoint, min_self] at hgap
  have hCA : C + 1 - A = B := by dsimp [C]; ring
  have hCAB : C + 1 - 2 * A = B - A := by dsimp [C]; ring
  have hgap' : 0 < (C - 1) * (B * Real.log B - A * Real.log A) -
      (B - A) * (C * Real.log C) := by
    simpa only [secantGap, hCA, hCAB] using hgap
  change entropySecant 1 C < entropySecant A B
  simp only [entropySecant, Real.log_one, mul_zero, sub_zero]
  apply (div_lt_div_iff₀ (sub_pos.mpr hC) (sub_pos.mpr hAB)).2
  nlinarith only [hgap']

/-- The secant with fixed left endpoint one is nondecreasing. -/
theorem entropySecant_one_mono {C D : ℝ} (hC : 1 < C) (hCD : C ≤ D) :
    entropySecant 1 C ≤ entropySecant 1 D := by
  have hD : 1 < D := lt_of_lt_of_le hC hCD
  have h := Real.convexOn_mul_log.monotoneOn_slope_gt
    (show (1 : ℝ) ∈ Ici 0 by norm_num)
    (show C ∈ {y ∈ Ici (0 : ℝ) | 1 < y} from ⟨show 0 ≤ C by linarith, hC⟩)
    (show D ∈ {y ∈ Ici (0 : ℝ) | 1 < y} from ⟨show 0 ≤ D by linarith, hD⟩) hCD
  simpa only [slope_def_field, entropySecant] using h

/-- A positive right shift and/or contraction raises the entropy secant.
This is the scalar inequality used in unknown Gamma-shape identification. -/
theorem entropySecant_strict {A B C : ℝ} (hA : 1 < A) (hAB : A < B)
    (hC : 1 < C) (hbound : C ≤ A + B - 1) :
    entropySecant 1 C < entropySecant A B :=
  lt_of_le_of_lt (entropySecant_one_mono hC hbound)
    (entropySecant_equal_center hA hAB)

end RateVariation
