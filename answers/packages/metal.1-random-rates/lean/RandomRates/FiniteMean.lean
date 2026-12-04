import RandomRates.Defs

namespace RandomRates

open scoped BigOperators

variable {n : ℕ} (L : RateLaw n)

@[simp] theorem mean_const (a : ℝ) : mean L (fun _ => a) = a := by
  simp [mean, ← Finset.sum_mul, L.weight_sum]

theorem mean_add (f g : Fin (n + 1) → ℝ) :
    mean L (fun i => f i + g i) = mean L f + mean L g := by
  simp [mean, mul_add, Finset.sum_add_distrib]

theorem mean_sub (f g : Fin (n + 1) → ℝ) :
    mean L (fun i => f i - g i) = mean L f - mean L g := by
  simp [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_mul_const (f : Fin (n + 1) → ℝ) (a : ℝ) :
    mean L (fun i => f i * a) = mean L f * a := by
  unfold mean
  rw [Finset.sum_mul]
  simp only [mul_assoc]

theorem mean_const_mul (a : ℝ) (f : Fin (n + 1) → ℝ) :
    mean L (fun i => a * f i) = a * mean L f := by
  unfold mean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem mean_mono {f g : Fin (n + 1) → ℝ} (h : ∀ i, f i ≤ g i) :
    mean L f ≤ mean L g := by
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (h i) (L.weight_pos i).le

theorem mean_strict_mono {f g : Fin (n + 1) → ℝ}
    (h : ∀ i, f i ≤ g i) (j : Fin (n + 1)) (hj : f j < g j) :
    mean L f < mean L g := by
  apply Finset.sum_lt_sum
  · intro i _
    exact mul_le_mul_of_nonneg_left (h i) (L.weight_pos i).le
  · exact ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left hj (L.weight_pos j)⟩

theorem mean_nonneg {f : Fin (n + 1) → ℝ} (h : ∀ i, 0 ≤ f i) :
    0 ≤ mean L f := by
  simpa using mean_mono L (f := fun _ => 0) h

theorem mean_pos {f : Fin (n + 1) → ℝ} (h : ∀ i, 0 < f i) :
    0 < mean L f := by
  have h' := mean_strict_mono L (f := fun _ => 0) (g := f)
    (fun i => (h i).le) 0 (h 0)
  simpa using h'

theorem mean_le_const {f : Fin (n + 1) → ℝ} {a : ℝ} (h : ∀ i, f i ≤ a) :
    mean L f ≤ a := by
  simpa using mean_mono L h

theorem const_le_mean {f : Fin (n + 1) → ℝ} {a : ℝ} (h : ∀ i, a ≤ f i) :
    a ≤ mean L f := by
  simpa using mean_mono L h

/-- Exact finite variance identity, including arbitrary positive mixture weights. -/
theorem variance_identity (f : Fin (n + 1) → ℝ) :
    mean L (fun i => (f i - mean L f) ^ 2) =
      mean L (fun i => (f i) ^ 2) - (mean L f) ^ 2 := by
  have h : (fun i => (f i - mean L f) ^ 2) =
      (fun i => (f i) ^ 2 - (2 * mean L f) * f i + (mean L f) ^ 2) := by
    funext i
    ring
  rw [h, mean_add, mean_sub, mean_const_mul, mean_const]
  ring

theorem squared_mean_le_mean_square (f : Fin (n + 1) → ℝ) :
    (mean L f) ^ 2 ≤ mean L (fun i => (f i) ^ 2) := by
  have h := mean_nonneg L (fun i => sq_nonneg (f i - mean L f))
  rw [variance_identity] at h
  linarith

end RandomRates
