import AnomalyScore.Defs

namespace AnomalyScore

/-- Normal and anomalous cut CFs have the same strictly positive transformed
advantage.  The sign of `p-q` is immaterial. -/
theorem centered_square_gap {p q : ℝ} (h : p + 2 * q = 1) :
    centeredSquare p - centeredSquare q = 3 * (p - q) ^ 2 := by
  have hp : p = 1 - 2 * q := by linarith
  rw [hp]
  unfold centeredSquare
  ring

theorem centered_square_universal : UniversalCut centeredSquare := by
  intro p q _ _ h hne
  have hgap := centered_square_gap h
  have hsq : 0 < (p - q) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  linarith

/-- Among scalar polynomial transforms of degree at most two, the centered
square is forced, up to positive scaling and an additive constant. -/
theorem quadratic_characterization (A B C : ℝ) :
    UniversalCut (quadratic A B C) ↔ 0 < A ∧ B = -(2 / 3 : ℝ) * A := by
  constructor
  · intro h
    let D : ℝ := 2 * A / 3 + B
    have hzero : D = 0 := by
      by_contra hD
      let k : ℝ := 12 * (|A| + |D| + 1)
      have hk : 0 < k := by dsimp [k]; positivity
      have hka : 0 < k - A := by
        dsimp [k]
        linarith [le_abs_self A, abs_nonneg A, abs_nonneg D]
      let t : ℝ := -D / k
      have ht : |t| < (1 / 12 : ℝ) := by
        dsimp [t]
        rw [abs_div, abs_neg, abs_of_pos hk]
        apply (div_lt_iff₀ hk).2
        dsimp [k]
        linarith [abs_nonneg A]
      have htne : t ≠ 0 := by
        exact div_ne_zero (neg_ne_zero.mpr hD) (ne_of_gt hk)
      let p : ℝ := 1 / 3 + 2 * t
      let q : ℝ := 1 / 3 - t
      have hp : 0 < p := by
        have hl := (abs_lt.mp ht).1
        dsimp [p]
        linarith
      have hq : 0 < q := by
        have hu := (abs_lt.mp ht).2
        dsimp [q]
        linarith
      have hpq : p + 2 * q = 1 := by dsimp [p, q]; ring
      have hne : p ≠ q := by
        intro heq
        apply htne
        dsimp [p, q] at heq
        linarith
      have hpos := h p q hp hq hpq hne
      have hid : quadratic A B C p - quadratic A B C q =
          -(3 * D ^ 2 * (k - A)) / k ^ 2 := by
        dsimp [quadratic, p, q, t, D]
        field_simp [ne_of_gt hk]
        ring
      have hnum : 0 < 3 * D ^ 2 * (k - A) := by
        have hs := sq_pos_of_ne_zero hD
        positivity
      have hfrac : 0 < (3 * D ^ 2 * (k - A)) / k ^ 2 :=
        div_pos hnum (sq_pos_of_pos hk)
      rw [neg_div] at hid
      linarith
    have hB : B = -(2 / 3 : ℝ) * A := by
      dsimp [D] at hzero
      linarith
    refine ⟨?_, hB⟩
    have hx := h (1 / 2) (1 / 4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    dsimp [quadratic] at hx
    rw [hB] at hx
    nlinarith
  · rintro ⟨hA, hB⟩ p q _ _ hsum hne
    have hp : p = 1 - 2 * q := by linarith
    have hid : quadratic A B C p - quadratic A B C q = A * (p - q) ^ 2 / 3 := by
      rw [hB, hp]
      unfold quadratic
      ring
    have hs : 0 < (p - q) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hg : 0 < A * (p - q) ^ 2 / 3 := by positivity
    linarith

/-- The correction is a positive affine transformation of an integer score
when counts share a common sample size. -/
theorem unbiased_integer_identity {m k : ℝ} (hm : 1 < m) :
    unbiasedCountScore m k = 3 * integerCountScore m k / (m * (m - 1)) + 1 := by
  have hm0 : m ≠ 0 := by linarith
  have hm1 : m - 1 ≠ 0 := by linarith
  unfold unbiasedCountScore integerCountScore
  field_simp [hm0, hm1]
  ring

theorem unbiased_plugin_difference {m k : ℝ} (hm : 1 < m) :
    unbiasedCountScore m k - centeredSquare (k / m) =
      -9 * (k / m) * (1 - k / m) / (m - 1) := by
  have hm0 : m ≠ 0 := by linarith
  have hm1 : m - 1 ≠ 0 := by linarith
  unfold unbiasedCountScore centeredSquare
  field_simp [hm0, hm1]
  ring

/-- Sum of the pair kernel over all ordered distinct pairs of genes.  The
three terms count pairs with two, one, and zero occurrences of a topology. -/
theorem ordered_pair_count_identity (m k : ℝ) :
    4 * k * (k - 1) - 4 * k * (m - k) + (m - k) * (m - k - 1) =
      9 * k * (k - 1) - 6 * k * (m - 1) + m * (m - 1) := by
  ring

/-- The expected two-gene kernel is exactly the centered-square population
score.  The expression is the explicit independent Bernoulli sum. -/
theorem independent_pair_kernel (p : ℝ) :
    4 * p ^ 2 - 4 * p * (1 - p) + (1 - p) ^ 2 = centeredSquare p := by
  unfold centeredSquare
  ring

/-- Deterministic error propagation for empirical CFs in the simplex. -/
theorem centered_square_lipschitz {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    |centeredSquare p - centeredSquare q| ≤ 12 * |p - q| := by
  have hid : centeredSquare p - centeredSquare q =
      3 * (p - q) * (3 * (p + q) - 2) := by
    unfold centeredSquare
    ring
  have hb : |3 * (p + q) - 2| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    |centeredSquare p - centeredSquare q| =
        3 * |p - q| * |3 * (p + q) - 2| := by rw [hid]; simp [abs_mul]
    _ ≤ 3 * |p - q| * 4 := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 12 * |p - q| := by ring

/-- A finite algebraic form of the exchangeability calculation used in the
paper's network-model discussion.  The model-to-first-hit decomposition is
not a hypothesis hidden inside the optimizer theorem. -/
theorem first_hit_completion (h₀ h₁ h₂ r v₀ v₁ v₂ : ℝ)
    (h01 : v₀ = v₁) (h12 : v₁ = v₂) (hnorm : v₀ + v₁ + v₂ = 1) :
    h₀ + r * v₀ = h₀ + r / 3 ∧
    h₁ + r * v₁ = h₁ + r / 3 ∧
    h₂ + r * v₂ = h₂ + r / 3 := by
  have hv₀ : v₀ = 1 / 3 := by linarith
  have hv₁ : v₁ = 1 / 3 := by linarith
  have hv₂ : v₂ = 1 / 3 := by linarith
  rw [hv₀, hv₁, hv₂]
  constructor
  · ring
  constructor <;> ring

end AnomalyScore
