module
public import GuideDuration.Pairs

@[expose] public noncomputable section
namespace GuideDuration
open scoped BigOperators
open Choice

/-- Independent rounding and missing-case uncertainty on the loss scale. -/
theorem score_interval (x s e z : ℚ) (hs : 0 ≤ s) (le : s ≤ 1)
    (err : |e| ≤ 1/1000) (missing : |z| ≤ 1) :
    s * (x - 1/1000) - (1-s) ≤ s * (x+e) + (1-s)*z ∧
    s * (x+e) + (1-s)*z ≤ s * (x + 1/1000) + (1-s) := by
  obtain ⟨a,b⟩ := abs_le.mp err
  obtain ⟨c,d⟩ := abs_le.mp missing
  constructor <;> nlinarith

theorem robust_guide (x s : ℚ) (hs : 0 ≤ s) (le : s ≤ 1) :
    (∀ e z : ℚ, |e| ≤ 1/1000 → |z| ≤ 1 → 0 < s*(x+e) + (1-s)*z) ↔
      1 < s*(1 + x - 1/1000) := by
  constructor
  · intro h
    have := h (-1/1000) (-1) (by norm_num) (by norm_num)
    linarith
  · intro b e z he hz
    exact lt_of_lt_of_le (by linarith) (score_interval x s e z hs le he hz).1

theorem robust_joint (x s : ℚ) (hs : 0 ≤ s) (le : s ≤ 1) :
    (∀ e z : ℚ, |e| ≤ 1/1000 → |z| ≤ 1 → s*(x+e) + (1-s)*z < 0) ↔
      1 < s*(1 - x - 1/1000) := by
  constructor
  · intro h
    have := h (1/1000) 1 (by norm_num) (by norm_num)
    linarith
  · intro b e z he hz
    exact lt_of_le_of_lt (score_interval x s e z hs le he hz).2 (by linarith)

theorem balanced_cases (s : ℚ) (hs : 0 ≤ s) (le : s ≤ 1) :
    (∀ e z : ℚ, |e| ≤ 1/1000 → |z| ≤ 1 →
      0 < s*(benchmarkDifference (1/3) (1/3) (1/3) + e) + (1-s)*z) ↔
      375/434 < s := by
  rw [robust_guide _ _ hs le]
  unfold benchmarkDifference
  constructor <;> intro h <;> linarith

theorem decoder_scores (x y z : ℚ) (nonneg : 0 ≤ y) (positive : 0 < x)
    (total : x + y + z = 1) :
    x + (1-y) + (1-z) = 1 + 2*x ∧
    2*x + (1-y) + (1-z) = 1 + 3*x ∧
    (x*(1-y)*(1-z) ≤ y*(1-x)*(1-z) ↔ x ≤ y) := by
  refine ⟨by linarith,by linarith,?_⟩
  rw [mul_le_mul_iff_left₀ (by linarith : 0 < 1-z)]
  constructor <;> intro h <;> linarith

end GuideDuration
