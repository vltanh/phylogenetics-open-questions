import YuleAnomaly.Defs

namespace YuleAnomaly

theorem pair_budget (xs : List ℝ) :
    withinPairs xs + crossPairs xs = xs.sum * (xs.sum - 1) / 2 := by
  induction xs with
  | nil => simp [withinPairs, crossPairs]
  | cons x xs ih =>
    simp only [withinPairs, crossPairs, List.sum_cons]
    nlinarith [ih]

theorem crossPairs_mono {xs ys : List ℝ}
    (h : List.Forall₂ (fun x y => 0 ≤ x ∧ x ≤ y) xs ys) :
    0 ≤ xs.sum ∧ xs.sum ≤ ys.sum ∧ crossPairs xs ≤ crossPairs ys := by
  induction h with
  | nil => simp [crossPairs]
  | @cons x y xs ys hxy htail ih =>
    simp only [List.sum_cons, crossPairs]
    have hm := mul_le_mul hxy.2 ih.2.1 ih.1 (le_trans hxy.1 hxy.2)
    exact ⟨add_nonneg hxy.1 ih.1, add_le_add hxy.2 ih.2.1,
      add_le_add hm ih.2.2⟩

/-- The path-density calculation after integrated rates have been supplied. -/
theorem density_envelope {R S D : ℝ} (h : R - S ≤ D) :
    Real.exp (-S) ≤ Real.exp D * Real.exp (-R) := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Topology probabilities from the density envelope; no probability oracle is assumed. -/
theorem ranking_ratio_certificate {B D Z a b p q : ℝ}
    (hZ : 0 < Z) (hp : p ≤ Real.exp D * a / Z)
    (hq : Real.exp (-B) * b / Z ≤ q)
    (gap : Real.exp (B + D) * a < b) : p < q := by
  have e : Real.exp (-B) * Real.exp (B + D) = Real.exp D := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h := mul_lt_mul_of_pos_left gap (Real.exp_pos (-B))
  rw [← mul_assoc, e] at h
  have h' := mul_lt_mul_of_pos_right h (inv_pos.mpr hZ)
  exact lt_of_le_of_lt hp (lt_of_lt_of_le (by simpa [div_eq_mul_inv] using h') hq)

theorem logarithmic_certificate {B D Z a b p q : ℝ}
    (hZ : 0 < Z) (ha : 0 < a) (hb : 0 < b)
    (hp : p ≤ Real.exp D * a / Z) (hq : Real.exp (-B) * b / Z ≤ q)
    (gap : B + D < Real.log (b / a)) : p < q := by
  apply ranking_ratio_certificate hZ hp hq
  have h := Real.exp_lt_exp.mpr gap
  rw [Real.exp_log (div_pos hb ha)] at h
  exact (lt_div_iff₀ ha).mp h

/-- A rational strict test for the logarithmic certificate. -/
theorem rational_height_test {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : t < 1 - a / b) : t < Real.log (b / a) := by
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
  exact lt_of_lt_of_le h (by simpa [div_eq_mul_inv, mul_comm] using hlog)

end YuleAnomaly
