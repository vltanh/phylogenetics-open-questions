module

public import MigrationCounts.Defs

@[expose] public noncomputable section

namespace MigrationCounts
open Finset

variable {D : Type*} [Fintype D] [DecidableEq D]

theorem size_gain (x : Counts D) (i : Tag D) :
    size (gain x i) = size x + 1 := by
  have h : gain x i = fun j => x j + if j = i then 1 else 0 := by
    funext j
    unfold gain
    split <;> simp
  simp [size, h, sum_add_distrib]

theorem size_lose (x : Counts D) (i : Tag D) (hi : 0 < x i) :
    size (lose x i) + 1 = size x := by
  rw [← size_gain (lose x i) i]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp [gain, lose, Nat.sub_add_cancel hi]
  · simp [gain, lose, h]

theorem size_move (x : Counts D) (i : Tag D) (d : D) (hi : 0 < x i) :
    size (move x i d) = size x := by
  rw [move, size_gain, size_lose x i hi]

omit [DecidableEq D] in
theorem zero_counts (x : Counts D) (h : size x = 0) : ∀ i, x i = 0 := by
  exact fun i => (sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (x j))).1 h i (mem_univ i)

omit [Fintype D] [DecidableEq D] in
theorem release_nn (R : Rates D) (x : Counts D) (i : Tag D) :
    0 ≤ release R x i := by
  have := R.reset_nn i
  have := R.coal_nn i.1
  unfold release
  positivity

omit [Fintype D] [DecidableEq D] in
theorem killed_nn (R : Rates D) (x : Counts D) (i : Tag D) :
    0 ≤ killed R x i := by
  have := R.reset_nn (other i)
  have := R.coal_nn i.1
  unfold killed
  positivity

theorem size_pair (x : Counts D) (i : Tag D) :
    x i + x (other i) ≤ size x := by
  have h : i ≠ other i := by
    rcases i with ⟨d,b⟩
    cases b <;> simp [other]
  rw [← sum_pair h]
  exact sum_le_sum_of_subset (subset_univ _)

theorem intensity_bound (R : Rates D) (n : ℕ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : ∀ i, R.reset i + R.reset (other i) + ∑ d, R.jump i.1 d ≤ a)
    (hc : ∀ d, R.coal d ≤ b) (x : Counts D) (h : size x ≤ n) :
    intensity R x ≤ n * (a + b / 2 * ((n - 1 : ℕ) : ℝ)) := by
  let u := a + b / 2 * ((n - 1 : ℕ) : ℝ)
  calc
    _ ≤ ∑ i, (x i : ℝ) * u := by
      apply sum_le_sum
      intro i _
      rcases Nat.eq_zero_or_pos (x i) with hi | hi
      · simp [hi]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hp := size_pair x i
      have he : ((x i - 1 : ℕ) : ℝ) + x (other i) ≤ ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show x i - 1 + x (other i) ≤ n - 1 by omega)
      have hl := mul_le_mul (div_le_div_of_nonneg_right (hc i.1) (by norm_num : (0:ℝ) ≤ 2))
        he (by positivity) (by positivity)
      unfold rowRate release killed
      dsimp [u]
      linarith [hr i]
    _ = (size x : ℝ) * u := by rw [← sum_mul, size, Nat.cast_sum]
    _ ≤ n * u := mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by dsimp [u]; positivity)

end MigrationCounts
