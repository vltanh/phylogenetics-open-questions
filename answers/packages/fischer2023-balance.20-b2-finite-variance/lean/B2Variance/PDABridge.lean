module

public import B2Variance.Uniform

@[expose] public section

namespace B2Variance

theorem entropy_iso {a b : Tree} (h : Iso a b) : entropy a = entropy b := by
  induction h with
  | leaf => rfl
  | keep h₁ h₂ ih₁ ih₂ => simp only [entropy, ih₁, ih₂]
  | swap h₁ h₂ ih₁ ih₂ => simp only [entropy, ih₁, ih₂]; ring

theorem labelledCount_doubleFactorial (n : ℕ) :
    labelledCount (n + 1) = Nat.doubleFactorial (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [labelledCount, ih, show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega,
      Nat.doubleFactorial_add_two]

theorem labelledCount_plane (n : ℕ) :
    (labelledCount n : ℚ) = (Nat.factorial (n + 1) : ℚ) * catalan n / 2 ^ n := by
  induction n with
  | zero => norm_num [labelledCount]
  | succ n ih =>
    rw [labelledCount, Nat.cast_mul, ih, catalan_ratio,
      Nat.factorial_succ (n + 1), pow_succ]
    push_cast
    have hn : (n + 2 : ℚ) ≠ 0 := by positivity
    have hp : (2 : ℚ) ^ n ≠ 0 := by positivity
    field_simp
    ring

theorem pdaSplit_catalan (a b : ℕ) :
    pdaSplit a b = (catalan a : ℚ) * catalan b / catalan (a + b + 1) := by
  have hcNat := Nat.choose_mul_factorial_mul_factorial
    (n := a + b + 2) (k := a + 1) (by omega)
  rw [show a + b + 2 - (a + 1) = b + 1 by omega] at hcNat
  have hc : ((a + b + 2).choose (a + 1) : ℚ) *
      (Nat.factorial (a + 1) : ℚ) * (Nat.factorial (b + 1) : ℚ) =
      Nat.factorial (a + b + 2) := by exact_mod_cast hcNat
  have hfa : (Nat.factorial (a + 1) : ℚ) ≠ 0 := by positivity
  have hfb : (Nat.factorial (b + 1) : ℚ) ≠ 0 := by positivity
  have hft : (Nat.factorial (a + b + 2) : ℚ) ≠ 0 := by positivity
  have hchoose : ((a + b + 2).choose (a + 1) : ℚ) =
      (Nat.factorial (a + b + 2) : ℚ) /
        ((Nat.factorial (a + 1) : ℚ) * Nat.factorial (b + 1)) := by
    apply (eq_div_iff (mul_ne_zero hfa hfb)).mpr
    simpa only [mul_assoc] using hc
  unfold pdaSplit
  rw [hchoose, labelledCount_plane a, labelledCount_plane b,
    labelledCount_plane (a + b + 1)]
  have hct := catalan_ne_zero (a + b + 1)
  have hpa : (2 : ℚ) ^ a ≠ 0 := by positivity
  have hpb : (2 : ℚ) ^ b ≠ 0 := by positivity
  simp only [pow_add, pow_one, Nat.add_assoc]
  field_simp

/-- Equality of the actual source-kernel PDA law and the uniform plane law. -/
theorem pda_eq_uniform (n : ℕ) (f : Tree → ℚ) : pda n f = uniform n f := by
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    cases n with
    | zero => simp [pda, uniform, treeTotal, shapes, total]
    | succ n =>
      rw [pda, uniform_root_split]
      apply Finset.sum_congr rfl
      intro i _
      rw [pdaSplit_catalan]
      have he : i.val + (n - i.val) + 1 = n + 1 := by omega
      rw [he]
      simp_rw [ih i.val i.isLt, ih (n - i.val) (by omega)]

theorem pda_variance_eq_uniform (n : ℕ) : variance (pda n) = variance (uniform n) := by
  simp only [variance, pda_eq_uniform]

theorem pda_mean (n : ℕ) : pda n entropy = 3 * n / (n + 2 : ℚ) := by
  rw [pda_eq_uniform, uniform_mean]

/-- Main source-model PDA formula, with n+1 leaves. -/
theorem pda_variance (n : ℕ) :
    variance (pda n) =
      2 * (2 * n + 1 : ℚ) * ((n : ℚ) ^ 2 + 5 * n + 12) /
        ((n + 2 : ℚ) ^ 2 * (n + 3)) - 4 * dClosed (n + 1) / (catalan n : ℚ) := by
  rw [pda_variance_eq_uniform, uniform_variance]

theorem pda_variance_step (n : ℕ) :
    variance (pda (n + 1)) =
      ((n : ℚ) - 1) * (n : ℚ) ^ 2 * (n + 1) /
        (2 * (n + 2 : ℚ) * (n + 3) ^ 2 * (n + 4)) -
      (n + 2 : ℚ) / (4 * (2 * n + 1)) * variance (pda n) := by
  rw [pda_variance_eq_uniform, pda_variance_eq_uniform, uniform_variance_step]

end B2Variance
