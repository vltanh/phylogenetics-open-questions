import RandomRates.FiniteMean

namespace RandomRates

theorem pass_pos (r t : ℝ) : 0 < pass r t := Real.exp_pos _

theorem pass_le_one {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) : pass r t ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  nlinarith

theorem pass_square (r t : ℝ) : (pass r t) ^ 2 = Real.exp (-(2 * r) * t) := by
  simp only [pass, pow_two]
  rw [← Real.exp_add]
  congr 1
  ring

theorem survive_split (c r t : ℝ) :
    survive c r t = Real.exp (-c * t) * (pass r t) ^ 2 := by
  rw [pass_square, ← Real.exp_add]
  unfold survive
  congr 1
  ring

theorem survive_pos (c r t : ℝ) : 0 < survive c r t := Real.exp_pos _

theorem survive_le_one {c r t : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (ht : 0 ≤ t) : survive c r t ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  nlinarith

theorem equilibrium_pos {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    0 < equilibrium c r := by
  unfold equilibrium
  exact div_pos hc (by linarith)

theorem equilibrium_le_one {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    equilibrium c r ≤ 1 := by
  unfold equilibrium
  exact (div_le_one (by linarith : 0 < c + 2 * r)).mpr (by linarith)

/-- Coalescence before the top of the edge contributes at least as much
correlation as coalescence at the top. The proof uses only exp(x) >= 1+x. -/
theorem early_lower {c r t : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (ht : 0 ≤ t) :
    (pass r t) ^ 2 * (1 - Real.exp (-c * t)) ≤
      equilibrium c r * (1 - survive c r t) := by
  let x := Real.exp (-c * t)
  let y := Real.exp (-(2 * r) * t)
  have hy : 0 < y := Real.exp_pos _
  have hcancel : Real.exp (2 * r * t) * y = 1 := by
    dsimp [y]
    rw [← Real.exp_add]
    convert Real.exp_zero using 1 <;> ring
  have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * r * t)) hy.le
  rw [hcancel] at h1
  have h2 : 1 - x ≤ c * t := by
    dsimp [x]
    linarith [Real.add_one_le_exp (-c * t)]
  have h3 := mul_le_mul_of_nonneg_left h1 hc.le
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * r * y)
  have hd : 0 < c + 2 * r := by linarith
  rw [pass_square, survive_split, pass_square]
  change y * (1 - x) ≤ c / (c + 2 * r) * (1 - x * y)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hd).mpr
  nlinarith

theorem early_strict {c r t : ℝ} (hc : 0 < c) (hr : 0 < r)
    (ht : 0 < t) :
    (pass r t) ^ 2 * (1 - Real.exp (-c * t)) <
      equilibrium c r * (1 - survive c r t) := by
  let x := Real.exp (-c * t)
  let y := Real.exp (-(2 * r) * t)
  have hy : 0 < y := Real.exp_pos _
  have hcancel : Real.exp (2 * r * t) * y = 1 := by
    dsimp [y]
    rw [← Real.exp_add]
    convert Real.exp_zero using 1 <;> ring
  have harg : 2 * r * t ≠ 0 := by positivity
  have h1 := mul_lt_mul_of_pos_right (Real.add_one_lt_exp harg) hy
  rw [hcancel] at h1
  have h2 : 1 - x ≤ c * t := by
    dsimp [x]
    linarith [Real.add_one_le_exp (-c * t)]
  have h3 := mul_lt_mul_of_pos_left h1 hc
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * r * y)
  have hd : 0 < c + 2 * r := by linarith
  rw [pass_square, survive_split, pass_square]
  change y * (1 - x) < c / (c + 2 * r) * (1 - x * y)
  rw [div_mul_eq_mul_div]
  apply (lt_div_iff₀ hd).mpr
  nlinarith

/-- A stronger floor retains the probability of coalescing inside the edge. -/
theorem single_floor {c r t F : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (ht : 0 ≤ t) :
    (pass r t) ^ 2 * ((1 - Real.exp (-c * t)) + Real.exp (-c * t) * F) ≤
      singleNext c r t F := by
  have h := early_lower hc hr ht
  unfold singleNext
  rw [survive_split c r t] at *
  nlinarith

theorem single_ge {c r t F : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (ht : 0 ≤ t) (hF : F ≤ 1) :
    (pass r t) ^ 2 * F ≤ singleNext c r t F := by
  have h := single_floor (F := F) hc hr ht
  have hx : Real.exp (-c * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hprod : 0 ≤ (1 - Real.exp (-c * t)) * (1 - F) :=
    mul_nonneg (by linarith) (by linarith)
  have hmul := mul_nonneg (sq_nonneg (pass r t)) hprod
  nlinarith

theorem single_gt_of_parent {c r t F : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (ht : 0 < t) (hF : F < 1) :
    (pass r t) ^ 2 * F < singleNext c r t F := by
  have h := single_floor (F := F) hc hr ht.le
  have hx : Real.exp (-c * t) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith)
  have hprod : 0 < (1 - Real.exp (-c * t)) * (1 - F) :=
    mul_pos (by linarith) (by linarith)
  have hmul := mul_pos (sq_pos_of_pos (pass_pos r t)) hprod
  nlinarith

theorem single_gt_of_rate {c r t F : ℝ} (hc : 0 < c) (hr : 0 < r)
    (ht : 0 < t) (hF : F ≤ 1) :
    (pass r t) ^ 2 * F < singleNext c r t F := by
  have h := early_strict hc hr ht
  have hx : Real.exp (-c * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hprod := mul_nonneg (sq_nonneg (pass r t))
    (mul_nonneg (by linarith : 0 ≤ 1 - Real.exp (-c * t)) (by linarith : 0 ≤ 1 - F))
  unfold singleNext
  rw [survive_split c r t] at *
  nlinarith

theorem single_pos {c r t F : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (ht : 0 ≤ t) (hF : 0 < F) : 0 < singleNext c r t F := by
  have he := equilibrium_pos hc hr
  have hs := survive_pos c r t
  have hs1 := survive_le_one hc hr ht
  have ha : 0 ≤ equilibrium c r * (1 - survive c r t) :=
    mul_nonneg he.le (by linarith)
  have hb := mul_pos hs hF
  unfold singleNext
  linarith

theorem single_interval {c r t F lo hi : ℝ}
    (hc : 0 < c) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (he : lo ≤ equilibrium c r ∧ equilibrium c r ≤ hi)
    (hF : lo ≤ F ∧ F ≤ hi) :
    lo ≤ singleNext c r t F ∧ singleNext c r t F ≤ hi := by
  have hs0 := (survive_pos c r t).le
  have hs1 := survive_le_one hc hr ht
  have h1 := mul_le_mul_of_nonneg_right he.1 (by linarith : 0 ≤ 1 - survive c r t)
  have h2 := mul_le_mul_of_nonneg_left hF.1 hs0
  have h3 := mul_le_mul_of_nonneg_right he.2 (by linarith : 0 ≤ 1 - survive c r t)
  have h4 := mul_le_mul_of_nonneg_left hF.2 hs0
  unfold singleNext
  constructor <;> nlinarith

theorem single_le_one {c r t F : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (ht : 0 ≤ t) (hF0 : 0 ≤ F) (hF1 : F ≤ 1) : singleNext c r t F ≤ 1 :=
  (single_interval hc hr ht ⟨(equilibrium_pos hc hr).le, equilibrium_le_one hc hr⟩
    ⟨hF0, hF1⟩).2

@[simp] theorem single_zero_time (c r F : ℝ) : singleNext c r 0 F = F := by
  simp [singleNext, survive]

theorem single_zero_rate (c t F : ℝ) (hc : c ≠ 0) :
    singleNext c 0 t F = (1 - Real.exp (-c * t)) + Real.exp (-c * t) * F := by
  simp [singleNext, equilibrium, survive, hc]

end RandomRates
