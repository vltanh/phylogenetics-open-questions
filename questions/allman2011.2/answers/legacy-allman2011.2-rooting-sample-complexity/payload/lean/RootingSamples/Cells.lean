import RootingSamples.Defs

open scoped BigOperators

namespace RootingSamples

theorem law_sum (X Y r : ℝ) : ∑ i, leftLaw X Y r i = 1 := by
  norm_num [leftLaw, Fin.sum_univ_succ, Major, Common, Small, High, Low, Gap]
  <;> ring

theorem cell_bounds {X Y r : ℝ} (h : Valid X Y r) :
    0 ≤ Small X Y r ∧ 0 ≤ Common X Y r ∧ 0 ≤ Major X Y r ∧
    X * Y / 18 ≤ Low X Y r ∧ Low X Y r ≤ High X Y r ∧
    0 ≤ Gap X Y r ∧ Low X Y r + Gap X Y r ≤ X * Y / 6 := by
  rcases h with ⟨hX, hX1, hY, hY1, hr, hr1⟩
  have hK : 0 < X * Y := mul_pos hX hY
  have hY2 : Y ^ 2 ≤ 1 := pow_le_one₀ hY.le hY1
  have hY20 : 0 ≤ Y ^ 2 := sq_nonneg Y
  have ht : Y ^ 2 * (9 + r) ≤ 10 := by
    calc
      Y ^ 2 * (9 + r) ≤ 1 * (9 + r) :=
        mul_le_mul_of_nonneg_right hY2 (by linarith)
      _ ≤ 10 := by linarith
  have hsmall : 0 ≤ Small X Y r := by
    unfold Small
    exact div_nonneg (mul_nonneg (mul_nonneg hX.le (pow_nonneg hY.le _))
      (by linarith)) (by norm_num)
  have hcommon : 0 ≤ Common X Y r := by
    have hh := mul_nonneg hX.le (sub_nonneg.mpr hY1)
    unfold Common
    nlinarith
  have hmajor : 0 ≤ Major X Y r := by
    have h1 := mul_nonneg (sub_nonneg.mpr hX1) (show 0 ≤ 1 - 2 * Y / 3 by linarith)
    have h2 := mul_nonneg hX.le (sub_nonneg.mpr hY1)
    unfold Major
    nlinarith
  have hlow : X * Y / 18 ≤ Low X Y r := by
    have hm := mul_nonneg hK.le (sub_nonneg.mpr ht)
    unfold Low
    nlinarith
  have hhigh : Low X Y r ≤ High X Y r := by
    have hm := mul_nonneg hY.le (sub_nonneg.mpr hX1)
    unfold High
    linarith
  have hgap : 0 ≤ Gap X Y r := by
    unfold Gap
    positivity
  have hupper : Low X Y r + Gap X Y r ≤ X * Y / 6 := by
    have hm := mul_nonneg (mul_nonneg hX.le (pow_nonneg hY.le 3))
      (show 0 ≤ 9 - 4 * r by linarith)
    unfold Low Gap
    nlinarith
  exact ⟨hsmall, hcommon, hmajor, hlow, hhigh, hgap, hupper⟩

theorem left_distribution {X Y r : ℝ} (h : Valid X Y r) :
    Distribution (leftLaw X Y r) := by
  obtain ⟨hsmall, hcommon, hmajor, hlow, hhigh, hgap, hupper⟩ := cell_bounds h
  have hK : 0 < X * Y := mul_pos h.1 h.2.2.1
  have hc : 0 ≤ Low X Y r := by linarith
  have ha : 0 ≤ High X Y r := hc.trans hhigh
  refine ⟨?_, law_sum X Y r⟩
  intro i
  fin_cases i <;> simp only [leftLaw, Matrix.cons_val_zero, Matrix.cons_val_succ]
  all_goals linarith

theorem right_distribution {X Y r : ℝ} (h : Valid X Y r) :
    Distribution (rightLaw X Y r) := by
  have hp := left_distribution h
  constructor
  · intro i; exact hp.1 _
  · unfold rightLaw
    rw [rootSwap.sum_comp]
    exact hp.2

theorem rootSwap_twice (i : Fin 15) : rootSwap (rootSwap i) = i := by
  fin_cases i <;> rfl

theorem signal_bounds {X Y r : ℝ} (h : Valid X Y r) :
    0 < Signal X Y r ∧ Signal X Y r ≤ 1 := by
  rcases h with ⟨hX, hX1, hY, hY1, hr, hr1⟩
  constructor
  · unfold Signal; positivity
  · unfold Signal
    have hY5 : Y ^ 5 ≤ 1 := pow_le_one₀ hY.le hY1
    have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
    calc
      X * Y ^ 5 * r ^ 2 ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by norm_num

theorem gap_signal_identity (X Y r : ℝ) :
    324 * Gap X Y r ^ 2 = X * Y * Signal X Y r := by
  unfold Gap Signal
  ring

/-- Rationalized square-root difference, with no division hypotheses hidden in a tactic. -/
theorem sqrt_gap_bounds {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    4 * a * (Real.sqrt (a + d) - Real.sqrt a) ^ 2 ≤ d ^ 2 ∧
    d ^ 2 ≤ 4 * (a + d) * (Real.sqrt (a + d) - Real.sqrt a) ^ 2 := by
  have hb : 0 ≤ a + d := add_nonneg ha hd
  have hs := Real.sq_sqrt ha
  have ht := Real.sq_sqrt hb
  have hn := Real.sqrt_nonneg a
  have hm := Real.sqrt_nonneg (a + d)
  have hmon : Real.sqrt a ≤ Real.sqrt (a + d) := Real.sqrt_le_sqrt (by linarith)
  have hsumlo : 4 * a ≤ (Real.sqrt (a + d) + Real.sqrt a) ^ 2 := by
    nlinarith [mul_nonneg hn (sub_nonneg.mpr hmon)]
  have hsumhi : (Real.sqrt (a + d) + Real.sqrt a) ^ 2 ≤ 4 * (a + d) := by
    nlinarith [mul_nonneg hm (sub_nonneg.mpr hmon)]
  have hfactor : (Real.sqrt (a + d) - Real.sqrt a) ^ 2 *
      (Real.sqrt (a + d) + Real.sqrt a) ^ 2 = d ^ 2 := by
    calc
      _ = ((Real.sqrt (a + d)) ^ 2 - (Real.sqrt a) ^ 2) ^ 2 := by ring
      _ = d ^ 2 := by rw [ht, hs]; ring
  constructor
  · have hm' := mul_le_mul_of_nonneg_left hsumlo
      (sq_nonneg (Real.sqrt (a + d) - Real.sqrt a))
    nlinarith [hfactor]
  · have hm' := mul_le_mul_of_nonneg_left hsumhi
      (sq_nonneg (Real.sqrt (a + d) - Real.sqrt a))
    nlinarith [hfactor]

theorem exact_affinity {X Y r : ℝ} (h : Valid X Y r) :
    Affinity (leftLaw X Y r) (rightLaw X Y r) = 1 - Deficit X Y r := by
  obtain ⟨hf, he, hu, hc, hca, hd, hcd⟩ := cell_bounds h
  have hk : 0 < X * Y := mul_pos h.1 h.2.2.1
  have hc0 : 0 ≤ Low X Y r := by linarith
  have ha0 : 0 ≤ High X Y r := hc0.trans hca
  have hmass : Major X Y r + 2 * Common X Y r + 6 * Small X Y r +
      2 * High X Y r + 4 * Low X Y r + 3 * Gap X Y r = 1 := by
    unfold Major Common Small High Low Gap
    ring
  norm_num [Affinity, leftLaw, rightLaw, rootSwap, Fin.sum_univ_succ]
  simp only [Real.mul_self_sqrt hu, Real.mul_self_sqrt he, Real.mul_self_sqrt hf]
  unfold Deficit
  nlinarith [Real.sq_sqrt ha0, Real.sq_sqrt (add_nonneg ha0 hd),
    Real.sq_sqrt hc0, Real.sq_sqrt (add_nonneg hc0 hd)]

theorem deficit_bounds {X Y r : ℝ} (h : Valid X Y r) :
    Signal X Y r / 108 ≤ Deficit X Y r ∧
    Deficit X Y r ≤ Signal X Y r / 24 := by
  obtain ⟨hf, he, hu, hc, hca, hd, hcd⟩ := cell_bounds h
  have hk : 0 < X * Y := mul_pos h.1 h.2.2.1
  have hc0 : 0 ≤ Low X Y r := by linarith
  have ha0 : 0 ≤ High X Y r := hc0.trans hca
  let ga := (Real.sqrt (High X Y r + Gap X Y r) - Real.sqrt (High X Y r)) ^ 2
  let gc := (Real.sqrt (Low X Y r + Gap X Y r) - Real.sqrt (Low X Y r)) ^ 2
  have hga : 0 ≤ ga := sq_nonneg _
  have hgc : 0 ≤ gc := sq_nonneg _
  have hga' := sqrt_gap_bounds ha0 hd
  have hgc' := sqrt_gap_bounds hc0 hd
  change 4 * High X Y r * ga ≤ Gap X Y r ^ 2 ∧
    Gap X Y r ^ 2 ≤ 4 * (High X Y r + Gap X Y r) * ga at hga'
  change 4 * Low X Y r * gc ≤ Gap X Y r ^ 2 ∧
    Gap X Y r ^ 2 ≤ 4 * (Low X Y r + Gap X Y r) * gc at hgc'
  have hloa := mul_nonneg (show 0 ≤ High X Y r - X * Y / 18 by linarith) hga
  have hloc := mul_nonneg (show 0 ≤ Low X Y r - X * Y / 18 by linarith) hgc
  have hupc := mul_nonneg (show 0 ≤ X * Y / 6 - (Low X Y r + Gap X Y r) by linarith) hgc
  have hid := gap_signal_identity X Y r
  have hlower : X * Y * (Signal X Y r / 108) ≤ X * Y * (ga + 2 * gc) := by
    nlinarith [hgc'.2, mul_nonneg hk.le hga]
  have hupper : X * Y * (ga + 2 * gc) ≤ X * Y * (Signal X Y r / 24) := by
    nlinarith [hga'.1, hgc'.1]
  constructor
  · exact (mul_le_mul_left hk).mp hlower
  · exact (mul_le_mul_left hk).mp hupper

end RootingSamples
