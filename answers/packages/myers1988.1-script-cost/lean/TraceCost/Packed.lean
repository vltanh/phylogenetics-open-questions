module
public import TraceCost.Scan
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TraceCost
open Finset
open scoped Classical

variable {α : Type}

theorem overhead {k : ℕ} (hk : 4 ≤ k) : k^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k h ih => rw [pow_succ 2 k]; nlinarith

theorem separation {k C : ℕ} (hk : 4 ≤ k) (big : 3*C < k) :
    C*(2^k/k + k + 1) < 2^k := by
  have non : 0 < k := by omega
  have h := overhead hk
  have hd := Nat.div_mul_le_self (2^k) k
  have u : (2^k/k + k + 1)*k ≤ 3*2^k := by nlinarith
  refine lt_of_mul_lt_mul_right ?_ non.le
  calc
    _ = C*((2^k/k + k + 1)*k) := by ring
    _ ≤ C*(3*2^k) := Nat.mul_le_mul_left _ u
    _ = 2^k*(3*C) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left big (by positivity)

theorem positiveScore (a : α) (B : List α) :
    Best unequal opening (a::B) B 1 ∧
    ∀ w, Script unequal opening (a::B) B 1 w → w = B.length+1 := by
  have h : missingBlock (a::B) B := ⟨[],[a],B,by simp,rfl,rfl⟩
  have ne : a::B ≠ B := fun e => (shorter h).ne (congrArg List.length e.symm)
  refine ⟨by simpa [gapScore,h,ne] using classified (a::B) B,?_⟩
  intro w d
  simpa using (one_gap d rfl).2

theorem packed (a : α) {k C : ℕ} (hk : 4 ≤ k) (big : 3*C < k) :
    ∃ A B : List α, A.length = 2^k+1 ∧ B.length = 2^k ∧ Best unequal opening A B 1 ∧
      ∀ w, Script unequal opening A B 1 w → C*(2^k/k+k+1) < w := by
  let B := List.replicate (2^k) a
  have h : B.length = 2^k := by simp [B]
  refine ⟨a::B,B,by simp [h],h,(positiveScore a B).1,fun w d => ?_⟩
  rw [(positiveScore a B).2 w d,h]
  exact Nat.lt_succ_of_lt (separation hk big)

end TraceCost
