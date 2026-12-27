import GlassSampling.Spectra

namespace GlassSampling
open Polynomial

/-- Extending only C samples leaves the AB list unchanged and adds wrong-pair times. -/
theorem outgroup_extension (ab wrong extra : List ℝ) :
    Wins ab (wrong ++ extra) → Wins ab wrong := by
  rintro ⟨t, ht, h⟩
  exact ⟨t, ht, fun u hu => h u (List.mem_append_left _ hu)⟩

theorem rootRescue_outgroup (m : ℕ) : rootRescue ((0, 0), m) = outgroupRescue m := by
  induction m with
  | zero => norm_num [rootRescue, rescueFuel, goodRate, totalRate, outgroupRescue]
  | succ m ih =>
    have ih' : rescueFuel m ((0, 0), m) = outgroupRescue m := by
      simpa [rootRescue] using ih
    have hstep : rootRescue ((0, 0), m + 1) = rescueFuel (m + 1) ((0, 0), m + 1) := by
      simp [rootRescue]
    rw [hstep, rescueFuel, outgroupRescue]
    simp only [goodRate, withinA, withinB, withinC, totalRate, downC, Nat.cast_zero,
      zero_mul, zero_div, zero_add, add_zero, Nat.succ_sub_one, ih', Nat.cast_add, Nat.cast_one]
    ring

theorem outgroup_rescue_exact (m : ℕ) : outgroupRescue m = 2 / (3 * ((m : ℝ) + 2)) := by
  induction m with
  | zero => norm_num [outgroupRescue]
  | succ m ih =>
    rw [outgroupRescue, ih]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h2 : (m : ℝ) + 2 ≠ 0 := by linarith
    have h3 : (m : ℝ) + 3 ≠ 0 := by linarith
    have h4 : (m : ℝ) + 4 ≠ 0 := by linarith
    push_cast
    field_simp
    <;> ring

theorem outgroup_rescue_decreases (m : ℕ) :
    rootRescue ((0, 0), m + 1) < rootRescue ((0, 0), m) := by
  rw [rootRescue_outgroup, rootRescue_outgroup, outgroup_rescue_exact, outgroup_rescue_exact]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  push_cast
  nlinarith

/-- Exact finite-state root rescue values used by the six-sequence comparison. -/
theorem small_rescue_table :
    rootRescue ((0, 0), 0) = 1/3 ∧ rootRescue ((0, 0), 1) = 2/9 ∧
    rootRescue ((0, 1), 0) = 7/18 ∧ rootRescue ((0, 1), 1) = 47/180 ∧
    rootRescue ((1, 0), 0) = 7/18 ∧ rootRescue ((1, 0), 1) = 47/180 ∧
    rootRescue ((1, 1), 0) = 43/90 ∧ rootRescue ((1, 1), 1) = 1/3 := by
  norm_num [rootRescue, rescueFuel, goodRate, badRate, totalRate,
    withinA, withinB, withinC, downA, downB, downC]

theorem two_allele_forward (x : ℝ) :
    (∀ i j : Fin 2, (abPoly x i j).eval 1 =
      (if i = 1 then x else 1-x) * (if j = 1 then x else 1-x)) ∧
    euler (abPoly x 1 1) = C 6 * abPoly x 1 1 ∧
    euler (abPoly x 1 0) = C 3 * abPoly x 1 0 - abPoly x 1 1 ∧
    euler (abPoly x 0 1) = C 3 * abPoly x 0 1 - abPoly x 1 1 ∧
    euler (abPoly x 0 0) = abPoly x 0 0 - abPoly x 1 0 - abPoly x 0 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [abPoly] <;> ring
  all_goals
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [abPoly, h01, eq_self, false_and, true_and, and_false,
      true_or, false_or, ite_true, ite_false, euler_add, euler_sub, euler_C_mul,
      euler_power, euler_X]
    ext n
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X]
    split_ifs <;> ring

theorem abPoly_eval (x y : ℝ) (i j : Fin 2) : (abPoly x i j).eval y = abTwo x y i j := by
  fin_cases i <;> fin_cases j <;> norm_num [abPoly, abTwo] <;> ring

/-- The polynomial is derived from actual no-crossing states and root races. -/
theorem doubled_formula (x y : ℝ) : doubledError x y = doubledPolynomial x y := by
  norm_num [doubledError, Fin.sum_univ_two, abTwo, cTwo, rootRescue, rescueFuel,
    goodRate, totalRate, withinA, withinB, withinC, downA, downB, downC,
    doubledPolynomial]
  ring

theorem budget_phase (x : ℝ) :
    doubledError x (1/2) - twoLocusError (1/2) = phaseCubic x / 17280 := by
  rw [doubled_formula]
  unfold doubledPolynomial twoLocusError phaseCubic
  ring

theorem finite_budget_reversal :
    doubledError (4/5) (1/2) = 6641/45000 ∧
    doubledError (1/2) (1/2) = 1247/5760 ∧
    doubledError (4/5) (1/2) < twoLocusError (1/2) ∧
    twoLocusError (1/2) < doubledError (1/2) (1/2) := by
  norm_num [doubled_formula, doubledPolynomial, twoLocusError]

theorem phase_strictAnti : StrictAntiOn phaseCubic (Set.Icc 0 1) := by
  intro x hx z hz hxz
  have hx2 : x^2 ≤ 1 := by simpa using pow_le_pow_left₀ hx.1 hx.2 2
  have hz2 : z^2 ≤ 1 := by simpa using pow_le_pow_left₀ hz.1 hz.2 2
  have hxz1 : x*z ≤ 1 := by simpa using mul_le_mul hx.2 hz.2 hz.1 zero_le_one
  have hb : 2*(x^2+x*z+z^2)+83*(x+z)-4080 < 0 := by linarith [hx.2, hz.2]
  have hp := mul_pos_of_neg_of_neg (sub_neg.mpr hxz) hb
  dsimp [phaseCubic]
  nlinarith

theorem phase_unique_root : ∃! x : ℝ,
    x ∈ Set.Icc (179/250) (717/1000) ∧ phaseCubic x = 0 := by
  have hc : ContinuousOn phaseCubic (Set.Icc (179/250) (717/1000)) := by
    unfold phaseCubic
    fun_prop
  have hv : (0 : ℝ) ∈ Set.Icc (phaseCubic (717/1000)) (phaseCubic (179/250)) := by
    norm_num [phaseCubic]
  obtain ⟨x, hx, hzero⟩ := intermediate_value_Icc' (by norm_num :
    (179/250 : ℝ) ≤ 717/1000) hc hv
  refine ⟨x, ⟨hx, hzero⟩, ?_⟩
  intro y hy
  have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> linarith [hx.1, hx.2]
  have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> linarith [hy.1.1, hy.1.2]
  apply phase_strictAnti.injOn hy01 hx01
  exact hy.2.trans hzero.symm

theorem phase_sign {r x : ℝ} (hr : r ∈ Set.Icc 0 1) (hx : x ∈ Set.Icc 0 1)
    (hzero : phaseCubic r = 0) : phaseCubic x < 0 ↔ r < x := by
  constructor
  · intro h
    by_contra hlt
    have hle : x ≤ r := le_of_not_gt hlt
    rcases hle.eq_or_lt with heq | hxr
    · simpa [heq, hzero] using h
    · have hm := phase_strictAnti hx hr hxr
      rw [hzero] at hm
      linarith
  · intro h
    have hm := phase_strictAnti hr hx h
    rwa [hzero] at hm

end GlassSampling
