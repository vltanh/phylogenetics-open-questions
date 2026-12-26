module

public import RatioObstruction.Defs

/-!
# The explicit limiting family

All recurrence statements concern the concrete pell and width definitions.
The invariant is stated without natural-number subtraction. The real-valued
version below has exactly the signed polynomial appearing in the paper.
The error estimate is proved by factoring the quadratic identity, with all
denominator and factor signs established explicitly.

This is a source-reviewed draft. No Lean compilation or kernel replay was run.
-/

@[expose] public section

namespace RatioObstruction

/-- Both entries of the recurrence are positive at every index. -/
theorem pell_positive (k : ℕ) :
    0 < (pell k).1 ∧ 0 < (pell k).2 := by
  induction k with
  | zero =>
      norm_num [pell]
  | succ k ih =>
      change 0 < 19 * (pell k).1 + 32 * (pell k).2 ∧
        0 < 16 * (pell k).1 + 27 * (pell k).2
      obtain ⟨ha, hb⟩ := ih
      constructor <;> omega

/-- The preserved Pell-type quadratic, in a subtraction-free natural-number form. -/
theorem pell_invariant (k : ℕ) :
    4 * (pell k).2 ^ 2 =
      (pell k).1 * (pell k).2 + 2 * (pell k).1 ^ 2 + 1 := by
  induction k with
  | zero =>
      norm_num [pell]
  | succ k ih =>
      change 4 * (16 * (pell k).1 + 27 * (pell k).2) ^ 2 =
        (19 * (pell k).1 + 32 * (pell k).2) *
          (16 * (pell k).1 + 27 * (pell k).2) +
        2 * (19 * (pell k).1 + 32 * (pell k).2) ^ 2 + 1
      nlinarith only [ih]

/-- The signed real polynomial used in the weighted obstruction is exactly one. -/
theorem pell_real_invariant (k : ℕ) :
    4 * ((pell k).2 : ℝ) ^ 2 -
      ((pell k).1 : ℝ) * ((pell k).2 : ℝ) -
      2 * ((pell k).1 : ℝ) ^ 2 = 1 := by
  have h :
      4 * ((pell k).2 : ℝ) ^ 2 =
        ((pell k).1 : ℝ) * ((pell k).2 : ℝ) +
          2 * ((pell k).1 : ℝ) ^ 2 + 1 := by
    exact_mod_cast pell_invariant k
  linarith

/-- Each step increases the width by at least one. -/
theorem pell_width_step (k : ℕ) : width k + 1 ≤ width (k + 1) := by
  obtain ⟨ha, hb⟩ := pell_positive k
  change (pell k).1 + 2 * (pell k).2 + 1 ≤
    (19 * (pell k).1 + 32 * (pell k).2) +
      2 * (16 * (pell k).1 + 27 * (pell k).2)
  omega

/-- The width tends to infinity at least at the stated explicit linear rate. -/
theorem pell_growth (k : ℕ) : k + 3 ≤ width k := by
  induction k with
  | zero =>
      norm_num [width, pell]
  | succ k ih =>
      have hstep := pell_width_step k
      omega

/-- The smaller quadratic root lies strictly between zero and one. -/
theorem limiting_constant_bounds :
    0 < limitingConstant ∧ limitingConstant < 1 := by
  have hs0 : 0 ≤ Real.sqrt (33 : ℝ) := Real.sqrt_nonneg _
  have hs2 : (Real.sqrt (33 : ℝ)) ^ 2 = 33 :=
    Real.sq_sqrt (by norm_num)
  have hs5 : (5 : ℝ) < Real.sqrt 33 := by
    by_contra h
    have hle : Real.sqrt (33 : ℝ) ≤ 5 := le_of_not_gt h
    have hp := mul_nonneg hs0 (sub_nonneg.mpr hle)
    nlinarith only [hs2, hle, hp]
  have hs6 : Real.sqrt (33 : ℝ) < 6 := by
    by_contra h
    have hle : (6 : ℝ) ≤ Real.sqrt 33 := le_of_not_gt h
    have hp := mul_nonneg (sub_nonneg.mpr hle)
      (add_nonneg hs0 (show (0 : ℝ) ≤ 6 by norm_num))
    nlinarith only [hs2, hp]
  dsimp [limitingConstant]
  constructor <;> nlinarith

/-- The defining quadratic of the smaller root. -/
theorem limiting_constant_polynomial :
    limitingConstant ^ 2 - 7 * limitingConstant + 4 = 0 := by
  have hs2 : (Real.sqrt (33 : ℝ)) ^ 2 = 33 :=
    Real.sq_sqrt (by norm_num)
  dsimp [limitingConstant]
  nlinarith only [hs2]

/-- The limiting obstruction is approached strictly from above, with a quadratic
error bound in the concrete recurrence width. -/
theorem ratio_error (k : ℕ) :
    0 < pellRatio k - limitingConstant ∧
      pellRatio k - limitingConstant < 2 / (5 * (width k : ℝ) ^ 2) := by
  let a : ℝ := ((pell k).1 : ℝ)
  let b : ℝ := ((pell k).2 : ℝ)
  let W : ℝ := (width k : ℝ)
  let R : ℝ := pellRatio k
  let L : ℝ := limitingConstant
  have ha : 0 < a := by
    dsimp [a]
    exact_mod_cast (pell_positive k).1
  have hb : 0 < b := by
    dsimp [b]
    exact_mod_cast (pell_positive k).2
  have hW : W = a + 2 * b := by
    simp [W, a, b, width]
  have hWpos : 0 < W := by linarith
  have hWsq : 0 < W ^ 2 := sq_pos_of_pos hWpos
  have hR : R = 2 * b / W := rfl
  have hRW : R * W = 2 * b := by
    rw [hR]
    exact div_mul_cancel₀ _ (ne_of_gt hWpos)
  have hRpos : 0 < R := by
    rw [hR]
    exact div_pos (mul_pos (by norm_num) hb) hWpos
  have hRlt : R < 1 := by
    rw [hR]
    apply (div_lt_iff₀ hWpos).2
    linarith
  have hLpos : 0 < L := limiting_constant_bounds.1
  have hLlt : L < 1 := limiting_constant_bounds.2
  have hLpoly : L ^ 2 - 7 * L + 4 = 0 := limiting_constant_polynomial
  have hinv : 4 * b ^ 2 - a * b - 2 * a ^ 2 = 1 := by
    simpa only [a, b] using pell_real_invariant k
  have hscaled : W ^ 2 * (R ^ 2 - 7 * R + 4) = -2 := by
    calc
      W ^ 2 * (R ^ 2 - 7 * R + 4) =
          (R * W) ^ 2 - 7 * W * (R * W) + 4 * W ^ 2 := by ring
      _ = (2 * b) ^ 2 - 7 * W * (2 * b) + 4 * W ^ 2 := by
        simp only [hRW]
      _ = -2 := by
        rw [hW]
        nlinarith only [hinv]
  have hfactor : W ^ 2 * (R - L) * (7 - R - L) = 2 := by
    calc
      W ^ 2 * (R - L) * (7 - R - L) =
          -(W ^ 2 * (R ^ 2 - 7 * R + 4)) +
            W ^ 2 * (L ^ 2 - 7 * L + 4) := by ring
      _ = 2 := by rw [hscaled, hLpoly]; ring
  have hlast : 5 < 7 - R - L := by linarith
  have herror : 0 < R - L := by
    by_contra h
    have hnonpos : R - L ≤ 0 := le_of_not_gt h
    have hp : W ^ 2 * (R - L) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hWsq) hnonpos
    have hp' : W ^ 2 * (R - L) * (7 - R - L) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hp (by linarith)
    linarith only [hfactor, hp']
  have hproduct : 0 < W ^ 2 * (R - L) := mul_pos hWsq herror
  have hstrict :
      (W ^ 2 * (R - L)) * 5 <
        (W ^ 2 * (R - L)) * (7 - R - L) :=
    mul_lt_mul_of_pos_left hlast hproduct
  have hbound : R - L < 2 / (5 * W ^ 2) := by
    apply (lt_div_iff₀ (by positivity : (0 : ℝ) < 5 * W ^ 2)).2
    nlinarith only [hstrict, hfactor]
  exact ⟨herror, hbound⟩


/-- Every positive error tolerance is realized by a finite member of the explicit
family. This is the precise limiting deduction used for the upper barrier. -/
theorem ratios_approach (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, pellRatio k < limitingConstant + ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / (5 * ε))
  let W : ℝ := (width k : ℝ)
  have hwidth : (k : ℝ) + 3 ≤ W := by
    dsimp [W]
    exact_mod_cast pell_growth k
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hWone : 1 ≤ W := by linarith
  have hWpos : 0 < W := by linarith
  have hWsq : W ≤ W ^ 2 := by
    nlinarith [sq_nonneg (W - 1)]
  have hkw : (k : ℝ) < W ^ 2 := by linarith
  have hscale : (0 : ℝ) < 5 * ε := by positivity
  have htwo : (2 : ℝ) < (k : ℝ) * (5 * ε) :=
    (div_lt_iff₀ hscale).mp hk
  have hmul := mul_lt_mul_of_pos_right hkw hscale
  have hden : (0 : ℝ) < 5 * W ^ 2 := by positivity
  have hsmall : 2 / (5 * W ^ 2) < ε := by
    apply (div_lt_iff₀ hden).2
    nlinarith only [htwo, hmul]
  have herror : pellRatio k - limitingConstant < 2 / (5 * W ^ 2) :=
    (ratio_error k).2
  refine ⟨k, ?_⟩
  linarith only [herror, hsmall]

end RatioObstruction
