import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

namespace RateCalibration.GammaTripod

private theorem power_secant (a b q : ℝ) (hab : a < b) (hq : 1 < q) :
    ∃ z ∈ Set.Ioo a b, q * z^(q-1) * (b-a) = b^q-a^q := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => t^q) (q*x^(q-1)) x :=
    Real.hasDerivAt_rpow_const (Or.inr hq.le)
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t^q)
    (fun x => q*x^(q-1)) hab
    ((continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)).continuousOn)
    (fun x _ => hd x)
  exact ⟨z,hz,(eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he⟩

private theorem above_tangent (u v c q : ℝ) (hq : 1 < q) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (cross : (c ≤ v ∧ v < u) ∨ (u < v ∧ v ≤ c)) :
    q*c^(q-1)*(u-v) < u^q-v^q := by
  rcases cross with ⟨hv,h⟩ | ⟨h,hv⟩
  · obtain ⟨z,hz,he⟩ := power_secant v u q h hq
    have hs := Real.rpow_lt_rpow hc (hv.trans_lt hz.1) (sub_pos.mpr hq)
    rw [← he]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hs (by linarith)) (by linarith)
  · obtain ⟨z,hz,he⟩ := power_secant u v q h hq
    have hs := Real.rpow_lt_rpow (hu.trans hz.1.le) (hz.2.trans_le hv) (sub_pos.mpr hq)
    have hr := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hs (show 0<q by linarith))
      (sub_pos.mpr h)
    linarith only [he,hr]

/-- Matching the average attenuation and crossing once in ordered categories
forces strict separation at every larger power, for any positive weights. -/
theorem weighted_power_gap {ι : Type*} [Fintype ι] (u v w : ι → ℝ) (c q : ℝ)
    (hq : 1 < q) (hc : 0 ≤ c) (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, 0 < w i)
    (cross : ∀ i, u i = v i ∨ (c ≤ v i ∧ v i < u i) ∨ (u i < v i ∧ v i ≤ c))
    (different : ∃ i, u i ≠ v i) (matched : ∑ i, w i*u i = ∑ i, w i*v i) :
    (∑ i, w i*(v i)^q) < ∑ i, w i*(u i)^q := by
  let d := q*c^(q-1)
  have strict (i) (hi : u i ≠ v i) : w i*(v i)^q + d*(w i*u i-w i*v i) < w i*(u i)^q := by
    have H := above_tangent (u i) (v i) c q hq hc (hu i) ((cross i).resolve_left hi)
    dsimp [d]
    nlinarith only [mul_lt_mul_of_pos_left H (hw i)]
  obtain ⟨j,hj⟩ := different
  have H : (∑ i, (w i*(v i)^q + d*(w i*u i-w i*v i))) < ∑ i, w i*(u i)^q := by
    apply Finset.sum_lt_sum
    · intro i _
      by_cases h : u i = v i
      · simp [h]
      · exact (strict i h).le
    · exact ⟨j,Finset.mem_univ _,strict j hj⟩
  simpa [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, matched] using H

/-- The observable equality on a tripod picks at most one shape even when
some pair-mode exposures equal the triple exposure. -/
theorem unique_shape (A B C : ℝ → ℝ) (ha : StrictMono A) (hb : Monotone B)
    (hc : Monotone C) {x y : ℝ}
    (hx : A x+B x+C x=2) (hy : A y+B y+C y=2) : x=y := by
  have total : StrictMono (fun z => A z+B z+C z) := (ha.add_monotone hb).add_monotone hc
  exact total.injective (hx.trans hy.symm)

/-- The two measured mixed moments eliminate the three unknown arm lengths,
without requiring a clock or known decay ratios. -/
theorem mixed_balance (A B C h j k : ℝ) :
    j*(B+C)+k*(B+C)-h*(B+C) =
      (h*A+j*B+k*C-h*(A+B))+(h*A+k*B+j*C-h*(A+C)) := by ring

/-- Either of the two observable order tests follows from the shorter-arm
ratio bound; equality of the short arms only requires h ≤ j+k. -/
theorem mixed_order (A B C h j k : ℝ) (hb : C ≤ B)
    (hj : j ≤ h) (hk : 0 ≤ k) (ratio : (h-j)*B ≤ k*C) :
    h*(A+B) ≤ h*A+j*B+k*C ∧ h*(A+C) ≤ h*A+k*B+j*C := by
  constructor
  · linarith only [ratio]
  · have step := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hj)
    have step' := mul_le_mul_of_nonneg_left hb hk
    linarith only [step,step',ratio]

/-- One right-hand term in the mixed shape equation is nonincreasing. -/
theorem mixed_term_antitone (f g : ℝ → ℝ) (hf : Antitone f) (hg : Monotone g)
    (fpos : ∀ x, 0 ≤ f x) (gb : ∀ x, g x ≤ 1) :
    Antitone (fun x => f x * (1-g x)) := by
  intro a b hab
  exact mul_le_mul (hf hab) (sub_le_sub_left (hg hab) 1)
    (sub_nonneg.mpr (gb b)) (fpos a)

/-- The mixed shape equation admits at most one root when either side of
its monotone comparison is strict. -/
theorem mixed_root_unique (l r : ℝ → ℝ) (hl : Monotone l) (hr : Antitone r)
    (strict : StrictMono l ∨ StrictAnti r) {x y : ℝ} (hx : l x=r x) (hy : l y=r y) :
    x=y := by
  have sep (a b : ℝ) (h : a<b) : l a-r a < l b-r b := by
    rcases strict with left | right
    · linarith only [left h, hr h.le]
    · linarith only [hl h.le, right h]
  rcases lt_trichotomy x y with h | h | h
  · have := sep x y h
    linarith
  · exact h
  · have := sep y x h
    linarith

end RateCalibration.GammaTripod
