module
public import FragmentRefinement.NoiseDefs

@[expose] public noncomputable section

namespace FragmentRefinement

open MeasureTheory

private lemma clip_error (p a y : ℝ) (hy : 0 ≤ y) (hya : y ≤ a) :
    |max 0 (min a p) - y| ≤ |p-y| := by
  rcases le_total p 0 with hp | hp
  · rw [max_eq_left ((min_le_right a p).trans hp),
      abs_of_nonpos (sub_nonpos.mpr hy), abs_of_nonpos (sub_nonpos.mpr (hp.trans hy))]
    linarith
  rcases le_total a p with h | h
  · rw [min_eq_left h, max_eq_right (hy.trans hya), abs_of_nonneg (sub_nonneg.mpr hya),
      abs_of_nonneg (sub_nonneg.mpr (hya.trans h))]
    linarith
  · rw [min_eq_right h, max_eq_right hp]

private lemma log_error (x y c : ℝ) (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |Real.log x - Real.log y| ≤ |x-y| / c := by
  have step (u v : ℝ) (hu : c ≤ u) (hv : c ≤ v) :
      Real.log u - Real.log v ≤ |u-v| / c := by
    have pu := hc.trans_le hu
    have pv := hc.trans_le hv
    rw [← Real.log_div pu.ne' pv.ne']
    calc
      _ ≤ u/v - 1 := Real.log_le_sub_one_of_pos (div_pos pu pv)
      _ = (u-v)/v := by rw [sub_div, div_self pv.ne']
      _ ≤ |u-v|/v := div_le_div_of_nonneg_right (le_abs_self _) pv.le
      _ ≤ _ := div_le_div_of_nonneg_left (abs_nonneg _) hc hv
  exact abs_sub_le_iff.mpr ⟨step x y hx hy, by rw [abs_sub_comm x y]; exact step y x hy hx⟩

private lemma jc_exp (x : ℝ) : 1 - 4/3 * jcMismatch x = Real.exp (-4*x/3) := by
  unfold jcMismatch
  ring

theorem jc_distance_error (D d p : ℝ) (hd : 0 ≤ d) (hD : d ≤ D) :
    |jcDistance D p - d| ≤ Real.exp (4*D/3) * |p - jcMismatch d| := by
  let u := max 0 (min (jcMismatch D) p)
  have h₀ : 0 ≤ jcMismatch d := by
    unfold jcMismatch
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
  have h₁ : jcMismatch d ≤ jcMismatch D := by
    unfold jcMismatch
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) _)
      (by norm_num)
  have hu : u ≤ jcMismatch D := max_le (h₀.trans h₁) (min_le_left _ _)
  have bound (x : ℝ) (hx : x ≤ jcMismatch D) :
      Real.exp (-4*D/3) ≤ 1 - 4/3 * x := by linarith only [hx, jc_exp D]
  have eq : jcDistance D p - d =
      -(3/4) * (Real.log (1 - 4/3 * u) - Real.log (1 - 4/3 * jcMismatch d)) := by
    rw [jc_exp, Real.log_exp]
    unfold jcDistance u
    ring
  rw [eq, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/4)]
  calc
    _ ≤ 3/4 * (|(1 - 4/3*u) - (1 - 4/3 * jcMismatch d)| / Real.exp (-4*D/3)) :=
      mul_le_mul_of_nonneg_left (log_error _ _ _ (Real.exp_pos _) (bound u hu)
        (bound (jcMismatch d) h₁)) (by norm_num)
    _ = Real.exp (4*D/3) * |u - jcMismatch d| := by
      rw [show (1 - 4/3*u) - (1 - 4/3 * jcMismatch d) = -(4/3)*(u - jcMismatch d) by ring,
        abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4/3),
        show -4*D/3 = -(4*D/3) by ring, Real.exp_neg, div_inv_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (clip_error p _ _ h₀ h₁) (Real.exp_pos _).le

theorem level_comparison (x y x' y' ε Δ : ℝ) (he : 0 < ε) (hs : ε < Δ/16)
    (hx : |x' - x| ≤ 4*ε) (hy : |y' - y| ≤ 4*ε) (gap : x = y ∨ Δ ≤ |x-y|) :
    (|x' - y'| ≤ Δ/2 ↔ x = y) ∧
    (x' + Δ/2 < y' ↔ x < y) ∧ (y' + Δ/2 < x' ↔ y < x) := by
  rw [abs_le] at hx hy
  rw [abs_sub_le_iff]
  rcases gap with h | h
  · subst y
    constructor
    · exact iff_of_true ⟨by linarith, by linarith⟩ rfl
    · exact ⟨iff_of_false (by linarith) (lt_irrefl _), iff_of_false (by linarith) (lt_irrefl _)⟩
  rcases le_abs.mp h with h | h
  · exact ⟨iff_of_false (fun a => by linarith [a.1]) (by linarith),
      iff_of_false (by linarith) (by linarith), iff_of_true (by linarith) (by linarith)⟩
  · exact ⟨iff_of_false (fun a => by linarith [a.2]) (by linarith),
      iff_of_true (by linarith) (by linarith), iff_of_false (by linarith) (by linarith)⟩

/-- Only the marginal mismatch tails are needed for simultaneous control. -/
theorem jc_uniform_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M m : ℕ) (D ε : ℝ) (d : Fin M → ℝ) (p : Fin M → Ω → ℝ)
    (bounds : ∀ i, 0 ≤ d i ∧ d i ≤ D)
    (tails : ∀ i, (μ {ω | ε * Real.exp (-4*D/3) ≤ |p i ω - jcMismatch (d i)|}).toReal ≤
      2 * Real.exp (-2*(m:ℝ)*(ε * Real.exp (-4*D/3))^2)) :
    (μ {ω | ∃ i, ε ≤ |jcDistance D (p i ω) - d i|}).toReal ≤
      2 * (M:ℝ) * Real.exp (-2*(m:ℝ)*ε^2 * Real.exp (-8*D/3)) := by
  let event (i : Fin M) := {ω | ε * Real.exp (-4*D/3) ≤ |p i ω - jcMismatch (d i)|}
  refine (measureReal_mono ?_).trans ((measureReal_iUnion_fintype_le event).trans
    ((Finset.sum_le_sum (fun i _ => tails i)).trans_eq ?_))
  · rintro ω ⟨i, hi⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    change ε * Real.exp (-4*D/3) ≤ |p i ω - jcMismatch (d i)|
    rw [show -4*D/3 = -(4*D/3) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀' (Real.exp_pos _)]
    exact hi.trans (jc_distance_error D (d i) (p i ω) (bounds i).1 (bounds i).2)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_pow, pow_two (Real.exp _), ← Real.exp_add,
      show -4*D/3 + -4*D/3 = -8*D/3 by ring]
    ring_nf

end FragmentRefinement
