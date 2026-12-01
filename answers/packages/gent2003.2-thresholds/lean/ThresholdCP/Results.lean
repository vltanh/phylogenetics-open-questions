module
public import ThresholdCP.Defs
public section
open scoped Classical
namespace ThresholdCP

/-- Lemma 1. Nested equivalence layers encode decreasing depth thresholds. -/
theorem nested (n H : ℕ) (P : Input n H) (h : ℕ) :
    Equivalence (layers P h) ∧ ∀ i j, layers P (h+1) i j → layers P h i j := by
  sorry

/-- Lemma 1. Every feasible matrix supports each join made at a visited layer. -/
theorem sound (n H : ℕ) (P : Input n H) (D : Matrix n) (hf : feasible P D)
    (h : ℕ) (hh : h ≤ H+1) (i j : Fin n) (hij : layers P h i j) :
    h ≤ D i j := by
  sorry

/-- Theorem 2. The acceptance test is exact. -/
theorem feasibility (n H : ℕ) (P : Input n H) :
    accepted P ↔ ∃ D : Matrix n, feasible P D := by
  sorry

/-- Theorem 2. The accepted depth table is the least feasible matrix. -/
theorem least (n H : ℕ) (P : Input n H) (ha : accepted P) :
    feasible P (depth P) ∧ ∀ D : Matrix n, feasible P D → ∀ i j, depth P i j ≤ D i j := by
  sorry

/-- Theorem 3, doubling estimate for the list containing one repeatedly moved label. -/
theorem move_bound (n k : ℕ) (size : ℕ → ℕ) (hstart : 1 ≤ size 0)
    (hd : ∀ j < k, 2 * size j ≤ size (j+1)) (hend : size k ≤ n) :
    2^k ≤ n := by
  suffices lower : ∀ j ≤ k, 2^j ≤ size j by exact (lower k (le_refl _)).trans hend
  intro j hj
  induction j with
  | zero => simpa using hstart
  | succ i ih =>
    have hi : i < k := by omega
    calc
      2^(i+1) = 2 * 2^i := by rw [pow_succ, Nat.mul_comm]
      _ ≤ 2 * size i := Nat.mul_le_mul_left 2 (ih (by omega))
      _ ≤ size (i+1) := hd i hi

end ThresholdCP
