import BranchingTradeoff.Defs

set_option autoImplicit false

namespace BranchingTradeoff

lemma pow_ge_one {x : ℚ} (hx : 1 ≤ x) (n : ℕ) : 1 ≤ x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    nlinarith

lemma pow_mono_base {x y : ℚ} (hx : 0 ≤ x) (hxy : x ≤ y) (n : ℕ) :
    x ^ n ≤ y ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    have hxn : 0 ≤ x ^ n := pow_nonneg hx n
    have hyn : 0 ≤ y ^ n := pow_nonneg (le_trans hx hxy) n
    nlinarith

lemma pow_mono_exponent {x : ℚ} (hx : 1 ≤ x) {m n : ℕ} (hmn : m ≤ n) :
    x ^ m ≤ x ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add]
  have hm := pow_ge_one hx m
  have hk := pow_ge_one hx k
  nlinarith

@[simp] theorem shiftedCost_zero_left (c : ℕ) : shiftedCost 0 c = 2 := by
  rw [shiftedCost]
  simp

@[simp] theorem shiftedCost_zero_right (b : ℕ) :
    shiftedCost b 0 = (18 : ℚ) ^ b + 1 := by
  cases b with
  | zero => norm_num
  | succ b =>
    rw [shiftedCost]
    simp

theorem shiftedCost_succ (b c : ℕ) :
    shiftedCost (b + 1) (c + 1) =
      shiftedCost b (c + 1) + shiftedCost (b + 1) c := by
  rw [shiftedCost]
  simp

theorem shiftedCost_leaf_lower (b c : ℕ) :
    (18 : ℚ) ^ b + 1 ≤ shiftedCost b c := by
  induction b generalizing c with
  | zero => norm_num
  | succ b ih =>
    induction c with
    | zero => simp
    | succ c ihc =>
      rw [shiftedCost_succ]
      have hleft := ih (c + 1)
      have hp : 0 ≤ (18 : ℚ) ^ b := by positivity
      linarith

theorem cost_leaf_lower (b c : ℕ) : (18 : ℚ) ^ b ≤ cost b c := by
  have h := shiftedCost_leaf_lower b c
  unfold cost
  linarith

theorem cost_succ (b c : ℕ) :
    cost (b + 1) (c + 1) = cost b (c + 1) + cost (b + 1) c + 1 := by
  unfold cost
  rw [shiftedCost_succ]
  ring

/-- Paper Proposition 2.1, attainability of the envelope. -/
theorem cost_admissible : Admissible cost := by
  refine ⟨?_, ?_, ?_⟩
  · intro c
    norm_num [cost]
  · intro b
    simp [cost]
  · intro b c
    rw [cost_succ]
    exact le_max_right _ _

/-- Paper Proposition 2.1, pointwise maximality. -/
theorem admissible_le_cost (F : ℕ → ℕ → ℚ) (hF : Admissible F) (b c : ℕ) :
    F b c ≤ cost b c := by
  rcases hF with ⟨hleft, hbottom, hstep⟩
  induction b generalizing c with
  | zero => simpa only [cost, shiftedCost_zero_left, show (2 : ℚ) - 1 = 1 by norm_num] using hleft c
  | succ b ih =>
    induction c with
    | zero => simpa [cost] using hbottom (b + 1)
    | succ c ihc =>
      apply le_trans (hstep b c)
      apply max_le
      · exact cost_leaf_lower (b + 1) (c + 1)
      · have hl := ih (c + 1)
        rw [cost_succ]
        linarith

lemma potential_split (b c : ℕ) :
    potential b (c + 1) + potential (b + 1) c = potential (b + 1) (c + 1) := by
  unfold potential
  simp only [pow_succ]
  ring

lemma potential_diagonal (q : ℕ) : potential q q = (324 / 17 : ℚ) ^ q := by
  unfold potential
  rw [← mul_pow]
  norm_num

/-- Paper Theorem 2.2, the shifted product potential. -/
theorem shiftedCost_upper (b c : ℕ) : shiftedCost b c ≤ 2 * potential b c := by
  induction b generalizing c with
  | zero =>
    have h := pow_ge_one (by norm_num : (1 : ℚ) ≤ 18 / 17) c
    simp only [shiftedCost_zero_left, potential, pow_zero, one_mul]
    linarith
  | succ b ih =>
    induction c with
    | zero =>
      have h := pow_ge_one (by norm_num : (1 : ℚ) ≤ 18) (b + 1)
      simp only [shiftedCost_zero_right, potential, pow_zero, mul_one]
      linarith
    | succ c ihc =>
      rw [shiftedCost_succ]
      have hl := ih (c + 1)
      have hs := potential_split b c
      linarith

/-- Paper Theorem 2.2, every admissible recurrence. -/
theorem recurrence_upper (F : ℕ → ℕ → ℚ) (hF : Admissible F) (b c : ℕ) :
    F b c + 1 ≤ 2 * potential b c := by
  have h1 := admissible_le_cost F hF b c
  have h2 := shiftedCost_upper b c
  unfold cost at h1
  linarith

/-- Paper Corollary 2.3. -/
theorem rectangle_bound (F : ℕ → ℕ → ℚ) (hF : Admissible F)
    (b c q : ℕ) (hb : b ≤ q) (hc : c ≤ q) :
    F b c + 1 ≤ 2 * (324 / 17 : ℚ) ^ q := by
  have h18 := pow_mono_exponent (by norm_num : (1 : ℚ) ≤ 18) hb
  have hr := pow_mono_exponent (by norm_num : (1 : ℚ) ≤ 18 / 17) hc
  have hp : potential b c ≤ potential q q := by
    unfold potential
    apply mul_le_mul h18 hr
    · positivity
    · positivity
  have hu := recurrence_upper F hF b c
  rw [potential_diagonal] at hp
  linarith

/-- Paper Lemma 2.4: state guesses paid from the residual-penalty budget. -/
theorem state_guess_tradeoff (g b c : ℕ) :
    (2 : ℚ) ^ g * potential b c ≤ potential (g + b) c := by
  have hg := pow_mono_base (by norm_num : (0 : ℚ) ≤ 2)
    (by norm_num : (2 : ℚ) ≤ 18) g
  have hp : 0 ≤ potential b c := by unfold potential; positivity
  have hm := mul_le_mul_of_nonneg_right hg hp
  unfold potential at hm ⊢
  rw [pow_add]
  nlinarith

lemma errorBudget_split (b c : ℕ) :
    errorBudget b (c + 1) + errorBudget (b + 1) c ≤
      errorBudget (b + 1) (c + 1) := by
  unfold errorBudget
  simp only [pow_succ]
  have h : 0 ≤ (2 : ℚ) ^ b * (36 / 17 : ℚ) ^ c := by positivity
  nlinarith

lemma errorBudget_diagonal (q : ℕ) :
    errorBudget q q = 3 * (72 / 17 : ℚ) ^ q := by
  unfold errorBudget
  rw [mul_assoc, ← mul_pow]
  norm_num

theorem shiftedCost_interval (b c : ℕ) :
    potential b c - errorBudget b c ≤ shiftedCost b c ∧
      shiftedCost b c ≤ potential b c + errorBudget b c := by
  induction b generalizing c with
  | zero =>
    have hr := pow_ge_one (by norm_num : (1 : ℚ) ≤ 18 / 17) c
    have hpow := pow_mono_base (by norm_num : (0 : ℚ) ≤ 18 / 17)
      (by norm_num : (18 / 17 : ℚ) ≤ 36 / 17) c
    simp only [shiftedCost_zero_left, potential, errorBudget, pow_zero,
      one_mul, mul_one]
    constructor <;> linarith
  | succ b ih =>
    induction c with
    | zero =>
      have h2 := pow_ge_one (by norm_num : (1 : ℚ) ≤ 2) (b + 1)
      simp only [shiftedCost_zero_right, potential, errorBudget, pow_zero, mul_one]
      constructor <;> linarith
    | succ c ihc =>
      rcases ih (c + 1) with ⟨hll, hlu⟩
      rcases ihc with ⟨hrl, hru⟩
      have hp := potential_split b c
      have he := errorBudget_split b c
      rw [shiftedCost_succ]
      constructor <;> linarith

/-- Paper Theorem 3.1, a finite error certificate for the exact envelope. -/
theorem exact_enclosure (b c : ℕ) :
    |shiftedCost b c - potential b c| ≤ errorBudget b c := by
  rcases shiftedCost_interval b c with ⟨hl, hu⟩
  apply abs_le.mpr
  constructor <;> linarith

/-- Paper Corollary 3.2, exponential accuracy on the diagonal. -/
theorem diagonal_enclosure (q : ℕ) :
    |shiftedCost q q - (324 / 17 : ℚ) ^ q| ≤ 3 * (72 / 17 : ℚ) ^ q := by
  have h := exact_enclosure q q
  rwa [potential_diagonal, errorBudget_diagonal] at h

/-- Paper Theorem 3.3: a uniform, two-sided sharp-rate certificate. -/
theorem diagonal_rate (q : ℕ) :
    (324 / 17 : ℚ) ^ q / 3 ≤ shiftedCost q q ∧
      shiftedCost q q ≤ 2 * (324 / 17 : ℚ) ^ q := by
  constructor
  · cases q with
    | zero => norm_num
    | succ q =>
      have hp := pow_mono_base (by norm_num : (0 : ℚ) ≤ 72 / 17)
        (by norm_num : (72 / 17 : ℚ) ≤ 324 / 17) q
      have he : 3 * (72 / 17 : ℚ) ^ (q + 1) ≤
          (2 / 3 : ℚ) * (324 / 17 : ℚ) ^ (q + 1) := by
        simp only [pow_succ]
        nlinarith
      have hl := (abs_le.mp (diagonal_enclosure (q + 1))).1
      linarith
  · have h := shiftedCost_upper q q
    rwa [potential_diagonal] at h

/-- Paper Proposition 3.4: no smaller diagonal base arises from a product
potential with a leaf-coordinate base at least 18 and a harmonic split bound. -/
theorem product_base_optimal (a d : ℚ) (ha : 18 ≤ a) (hd : 0 ≤ d)
    (hsplit : a + d ≤ a * d) : (324 / 17 : ℚ) ≤ a * d := by
  have ha0 : 0 ≤ a := by linarith
  have ha1 : 0 < a - 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsplit ha0
  have hpoly : 0 ≤ (a - 18) * (a - (18 / 17 : ℚ)) :=
    mul_nonneg (by linarith) (by linarith)
  have h1 : a * a ≤ (a - 1) * (a * d) := by nlinarith [hmul]
  have h2 : (324 / 17 : ℚ) * (a - 1) ≤ a * a := by nlinarith [hpoly]
  have h3 : (a - 1) * (324 / 17 : ℚ) ≤ (a - 1) * (a * d) := by
    nlinarith [h1, h2]
  exact (mul_le_mul_iff_right₀ ha1).mp h3

theorem product_base_attained :
    (18 : ℚ) + 18 / 17 = 18 * (18 / 17) ∧
      (18 : ℚ) * (18 / 17) = 324 / 17 := by norm_num

end BranchingTradeoff
