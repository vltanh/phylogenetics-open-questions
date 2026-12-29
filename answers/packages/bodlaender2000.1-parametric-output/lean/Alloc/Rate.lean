module
public import Alloc.Count
@[expose] public noncomputable section
namespace Alloc
open Finset

theorem envelope (A b L M : ℕ) (F : ℕ → ℕ → ℕ) (positive : 0 < M)
    (base : ∀ d, F 0 d = 1) (initial : ∀ i, F i 0 ≤ M)
    (step : ∀ i d, F (i+1) (d+1) ≤ A*b*F (i+1) d + L*F i d)
    (i d : ℕ) : F i d ≤ M * (L+1)^i * (A*b+1)^d := by
  induction d generalizing i with
  | zero =>
    rw [pow_zero,mul_one]
    exact (initial i).trans (Nat.le_mul_of_pos_right _ (by positivity))
  | succ d ih =>
    cases i with
    | zero =>
      rw [base]
      exact Nat.succ_le_of_lt (by positivity)
    | succ i =>
      refine (step i d).trans ?_
      refine (Nat.add_le_add (Nat.mul_le_mul_left _ (ih (i+1))) (Nat.mul_le_mul_left _ (ih i))).trans ?_
      rw [pow_succ (L+1) i,pow_succ (A*b+1) d]
      apply le_of_le_of_eq (Nat.le_add_right _ (M * (L+1)^i * (A*b+1)^d))
      ring

theorem exponent (A b a d : ℕ) (large : (A+1)^a ≤ b) (pos : 0 < b) :
    ((A*b+1)^d)^a ≤ (b^d)^(a+1) := by
  have e : (A*b+1)^a ≤ b^(a+1) := by
    calc
      _ ≤ ((A+1)*b)^a := Nat.pow_le_pow_left (by rw [Nat.add_mul]; omega) _
      _ = (A+1)^a*b^a := mul_pow _ _ _
      _ ≤ b*b^a := Nat.mul_le_mul_right _ large
      _ = _ := (pow_succ' _ _).symm
  rw [← pow_mul,Nat.mul_comm d a,pow_mul,← pow_mul (b) d,Nat.mul_comm d (a+1),pow_mul]
  exact Nat.pow_le_pow_left e d

theorem near_linear (A b L M a : ℕ) (F : ℕ → ℕ → ℕ)
    (positive : 0 < M) (large : (A+1)^a ≤ b) (pos : 0 < b)
    (base : ∀ d, F 0 d = 1) (initial : ∀ i, F i 0 ≤ M)
    (step : ∀ i d, F (i+1) (d+1) ≤ A*b*F (i+1) d + L*F i d)
    (i d n : ℕ) (pad : b^d ≤ b*n) :
    (F i d)^a ≤ (M*(L+1)^i)^a * b^(a+1) * n^(a+1) := by
  have h := Nat.pow_le_pow_left (envelope A b L M F positive base initial step i d) a
  rw [mul_pow] at h
  rw [mul_assoc,← mul_pow]
  exact h.trans (Nat.mul_le_mul_left _ ((exponent A b a d large pos).trans
    (Nat.pow_le_pow_left pad (a+1))))

theorem accumulate (larger smaller next rest A b L H : ℕ)
    (old : rest ≤ H * smaller)
    (row : next ≤ A*b*larger + L*smaller) :
    next + rest ≤ A*b*(larger+smaller) + (L+H)*smaller := by
  have le := Nat.le_add_right larger smaller
  rw [add_mul,← add_assoc]
  exact Nat.add_le_add (row.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _)) old

end Alloc
