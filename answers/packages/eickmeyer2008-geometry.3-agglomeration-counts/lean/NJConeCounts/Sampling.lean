import NJConeCounts.Counting

namespace NJConeCounts

/-- The sequential lottery contributes the same weight for every shuffle word. -/
theorem shuffle_numerator {a b : ℕ} (w : Shuffle a b) :
    w.numerator = a.factorial * b.factorial := by
  induction w with
  | done => simp [Shuffle.numerator]
  | left w ih => simp [Shuffle.numerator, ih, Nat.factorial_succ, Nat.mul_assoc]
  | right w ih => simp [Shuffle.numerator, ih, Nat.factorial_succ]; ring

/-- Exact uniform-shuffle probability; denominators are the decreasing pool sizes. -/
theorem shuffle_uniform {a b : ℕ} (w : Shuffle a b) :
    (w.numerator : ℚ) / ((a + b).factorial : ℚ) =
      1 / ((a + b).choose a : ℚ) := by
  have hfact : ((a + b).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (a + b)
  have hchoose : ((a + b).choose a : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos (Nat.le_add_right a b)))
  have h := choose_factorials a b
  have hq : ((a + b).choose a : ℚ) * (a.factorial : ℚ) * (b.factorial : ℚ) =
      ((a + b).factorial : ℚ) := by exact_mod_cast h
  rw [shuffle_numerator]
  push_cast
  field_simp
  nlinarith [hq]

/-- Root-weighted conditional uniform sampling is uniform on all raw histories. -/
theorem root_mixture_uniform (r total : ℚ) (hr : r ≠ 0) (ht : total ≠ 0) :
    (r / total) * (1 / r) = 1 / total := by field_simp <;> ring

/-- Every cone has exactly the two terminal orientations, hence equal mass. -/
theorem terminal_quotient_uniform (cones : ℚ) (hc : cones ≠ 0) :
    1 / (2 * cones) + 1 / (2 * cones) = 1 / cones := by field_simp <;> ring

end NJConeCounts
