import NNIParsimony.Defs

namespace NNIParsimony

/-! The scalar path calculation uses Pascal's identity and cross-multiplied
binomial ratios.  There is no division by a coefficient and no hidden
nonzero-support assumption. -/

private theorem pathCoeff_step (n j : ℕ) :
    pathCoeff (n + 2) (j + 1) =
      pathCoeff (n + 1) (j + 1) + 2 * pathCoeff n j := by
  by_cases hj : j ≤ n + 1
  · have h₁ : n + 2 + 1 - (j + 1) = (n + 1 - j) + 1 := by omega
    have h₂ : n + 1 + 1 - (j + 1) = n + 1 - j := by omega
    simp only [pathCoeff, h₁, h₂, Nat.choose_succ_succ', Nat.cast_add, pow_succ]
    ring
  · have h₁ : (n + 2 + 1 - (j + 1)).choose (j + 1) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    have h₂ : (n + 1 + 1 - (j + 1)).choose (j + 1) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    have h₃ : (n + 1 - j).choose j = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    simp only [pathCoeff, h₁, h₂, h₃, Nat.cast_zero, mul_zero, add_zero]

/-- The coefficient counts independent j-sets of the path, with two colours
per selected vertex.  The natural-number binomial convention also handles
every coefficient beyond the degree. -/
theorem path_coeff (n j : ℕ) : (pathPoly n).coeff j = pathCoeff n j := by
  induction n using Nat.twoStepInduction generalizing j with
  | zero =>
      by_cases hj : j = 0
      · subst j; norm_num [pathPoly, pathCoeff, Polynomial.coeff_one]
      · have hc : (0 + 1 - j).choose j = 0 :=
          Nat.choose_eq_zero_of_lt (by omega)
        simp [pathPoly, pathCoeff, hc, hj, Polynomial.coeff_one]
  | one =>
      by_cases hj₀ : j = 0
      · subst j; norm_num [pathPoly, pathCoeff, Polynomial.coeff_one]
      · by_cases hj₁ : j = 1
        · subst j; norm_num [pathPoly, pathCoeff, Polynomial.coeff_one]
        · have hc : (1 + 1 - j).choose j = 0 :=
            Nat.choose_eq_zero_of_lt (by omega)
          simp [pathPoly, pathCoeff, hc, hj₀, hj₁, Polynomial.coeff_X, Polynomial.coeff_one, eq_comm]
  | more n hn hn₁ =>
      cases j with
      | zero =>
          simp [pathPoly, mul_assoc, hn, hn₁, pathCoeff]
      | succ j =>
          rw [pathPoly, Polynomial.coeff_add, mul_assoc,
            Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_mul, hn₁, hn]
          exact (pathCoeff_step n j).symm

theorem path_coeff_nonnegative (n j : ℕ) : 0 ≤ (pathPoly n).coeff j := by
  rw [path_coeff]
  unfold pathCoeff
  positivity

theorem path_coeff_zero (n : ℕ) : (pathPoly n).coeff 0 = 1 := by
  simp [path_coeff, pathCoeff]

/-- A cross-multiplied adjacent-binomial identity, valid even off support. -/
private theorem choose_cross (t j : ℕ) :
    (j + 1) * (t + 1) * t.choose (j + 1) =
      (t + 1 - j) * (t - j) * (t + 1).choose j := by
  calc
    _ = (t.choose (j + 1) * (j + 1)) * (t + 1) := by ring
    _ = (t.choose j * (t - j)) * (t + 1) := by
      rw [Nat.choose_succ_right_eq]
    _ = (t.choose j * (t + 1)) * (t - j) := by ring
    _ = ((t + 1).choose j * (t + 1 - j)) * (t - j) := by
      rw [Nat.choose_mul_succ_eq]
    _ = _ := by ring

/-- The weighted coefficient ratio written without division. -/
theorem path_ratio (n j : ℕ) (h : 2 * j ≤ n) :
    ((j + 1 : ℕ) : ℤ) * ((n - j + 1 : ℕ) : ℤ) * pathCoeff n (j + 1) =
      2 * ((n - 2*j + 1 : ℕ) : ℤ) * ((n - 2*j : ℕ) : ℤ) * pathCoeff n j := by
  have h₁ : n - j + 1 - j = n - 2*j + 1 := by omega
  have h₂ : n - j - j = n - 2*j := by omega
  have hn₁ : n + 1 - j = n - j + 1 := by omega
  have hn₂ : n + 1 - (j + 1) = n - j := by omega
  have hc := choose_cross (n - j) j
  rw [h₁, h₂] at hc
  have hz :
      ((j + 1 : ℕ) : ℤ) * ((n - j + 1 : ℕ) : ℤ) *
        ((n - j).choose (j + 1) : ℤ) =
      ((n - 2*j + 1 : ℕ) : ℤ) * ((n - 2*j : ℕ) : ℤ) *
        ((n - j + 1).choose j : ℤ) := by exact_mod_cast hc
  simp only [pathCoeff, hn₁, hn₂, pow_succ]
  linear_combination (2 * (2 : ℤ)^j) * hz

private theorem pathCoeff_positive (n j : ℕ) (h : 2*j ≤ n + 1) :
    0 < pathCoeff n j := by
  have hc : 0 < ((n + 1 - j).choose j : ℤ) := by
    exact_mod_cast (Nat.choose_pos (by omega : j ≤ n + 1 - j))
  unfold pathCoeff
  positivity

/-- A path's weighted coefficients are strictly increasing through the
required range.  The bound is sharp at the immediately preceding length. -/
theorem path_coeff_increasing (n j : ℕ) (h : 3*j + 1 ≤ n) :
    (pathPoly n).coeff j < (pathPoly n).coeff (j + 1) := by
  rw [path_coeff, path_coeff]
  have ha := pathCoeff_positive n j (by omega)
  have he := path_ratio n j (by omega)
  have hq : ((j + 1 : ℕ) : ℤ) ≤ ((n - 2*j : ℕ) : ℤ) := by
    exact_mod_cast (show j + 1 ≤ n - 2*j by omega)
  have hp : 0 < ((n - 2*j : ℕ) : ℤ) := by
    exact_mod_cast (show 0 < n - 2*j by omega)
  have ht : ((n - j + 1 : ℕ) : ℤ) ≤ 2 * ((n - 2*j : ℕ) : ℤ) := by
    exact_mod_cast (show n - j + 1 ≤ 2 * (n - 2*j) by omega)
  have hden :
      ((j + 1 : ℕ) : ℤ) * ((n - j + 1 : ℕ) : ℤ) ≤
        ((n - 2*j : ℕ) : ℤ) * (2 * ((n - 2*j : ℕ) : ℤ)) :=
    mul_le_mul hq ht (by positivity) (by positivity)
  have hsucc : ((n - 2*j + 1 : ℕ) : ℤ) = ((n - 2*j : ℕ) : ℤ) + 1 := by
    simp only [Nat.cast_add, Nat.cast_one]
  have hnum :
      ((j + 1 : ℕ) : ℤ) * ((n - j + 1 : ℕ) : ℤ) <
        2 * ((n - 2*j + 1 : ℕ) : ℤ) * ((n - 2*j : ℕ) : ℤ) := by
    rw [hsucc]
    nlinarith
  have hmul := mul_lt_mul_of_pos_right hnum ha
  rw [← he] at hmul
  have hd : 0 ≤ ((j + 1 : ℕ) : ℤ) * ((n - j + 1 : ℕ) : ℤ) := by positivity
  by_contra hb
  have hb' : pathCoeff n (j + 1) ≤ pathCoeff n j := le_of_not_gt hb
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hb' hd)) hmul

/-- At length 3j the next coefficient is strictly smaller, including j=0.
This supplies an infinite family of sharp NNI obstructions. -/
theorem path_coeff_boundary_decreasing (j : ℕ) :
    (pathPoly (3*j)).coeff (j + 1) < (pathPoly (3*j)).coeff j := by
  rw [path_coeff, path_coeff]
  have ha := pathCoeff_positive (3*j) j (by omega)
  have he := path_ratio (3*j) j (by omega)
  have h₁ : 3*j - j + 1 = 2*j + 1 := by omega
  have h₂ : 3*j - 2*j + 1 = j + 1 := by omega
  have h₃ : 3*j - 2*j = j := by omega
  rw [h₁, h₂, h₃] at he
  have hj : 0 ≤ (j : ℤ) := by positivity
  have hnum : 2 * ((j + 1 : ℕ) : ℤ) * (j : ℤ) <
      ((j + 1 : ℕ) : ℤ) * ((2*j + 1 : ℕ) : ℤ) := by
    push_cast
    nlinarith
  have hmul := mul_lt_mul_of_pos_right hnum ha
  rw [← he] at hmul
  have hd : 0 ≤ ((j + 1 : ℕ) : ℤ) * ((2*j + 1 : ℕ) : ℤ) := by positivity
  by_contra hb
  have hb' : pathCoeff (3*j) j ≤ pathCoeff (3*j) (j + 1) := le_of_not_gt hb
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hb' hd)) hmul

end NNIParsimony
