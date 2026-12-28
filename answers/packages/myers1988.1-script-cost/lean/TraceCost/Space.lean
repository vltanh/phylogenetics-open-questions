module
public import TraceCost.Packed
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TraceCost
open Finset
open scoped Classical

theorem half {m : ℕ} (h : 2 ≤ m) :
    3*(m/2) ≤ 2*m ∧ 3*(m-m/2) ≤ 2*m := by omega

theorem area {m n x y : ℕ} (h : 2 ≤ m) (cut : x+y=n) :
    3*((m/2)*x + (m-m/2)*y) ≤ 2*(m*n) := by
  rw [← cut]
  nlinarith [Nat.mul_le_mul_right x (half h).1,Nat.mul_le_mul_right y (half h).2]

theorem work {m n a : ℕ} (tree : Rectangle m n a) : a ≤ 3*(m*n) := by
  induction tree with
  | stop => omega
  | branch h _ cut _ _ hl hr =>
    have q := area h cut
    omega

theorem frontier {b : Bool} {w s : ℕ} (q : Pending b w s) :
    s ≤ 2*w + (if b then 1 else 0) := by
  induction q with
  | empty => simp
  | task j h _ ih => split_ifs at * <;> omega
  | terminal _ ih => simp at *; omega

theorem space {b : Bool} {w s n : ℕ} (q : Pending b w s) (budget : w ≤ n) :
    s ≤ 2*n+1 := by
  have h := frontier q
  split_ifs at * <;> omega

theorem vertex {P I : Type} (cost : P → ℕ) (left right : I → ℕ)
    (join : I → P) (tight : ∀ i, cost (join i) = left i + right i)
    (cross : ∀ p, ∃ i, left i + right i ≤ cost p)
    (best : I) (least : ∀ i, left best + right best ≤ left i + right i) :
    ∀ p, cost (join best) ≤ cost p := by
  intro p
  obtain ⟨i,h⟩ := cross p
  rw [tight]
  exact (least i).trans h

theorem wave {s l f b x y : ℕ}
    (front : 3*f ≤ 2*s) (back : 3*b ≤ 2*s) (sizes : x+y≤l) :
    s*l + 3*(f*x) + 3*(b*y) ≤ 3*(s*l) := by
  nlinarith [Nat.mul_le_mul_left s sizes,Nat.mul_le_mul_right x front,Nat.mul_le_mul_right y back]

theorem balance {s p f b : ℕ}
    (cut : f+b ≤ s+p) (front : f ≤ b+p) (back : b ≤ f+p) (large : 6*p ≤ s) :
    3*f ≤ 2*s ∧ 3*b ≤ 2*s := by omega

theorem profiles (g : ℕ → ℕ) (cost : ∀ d, 2^(d+1)+2*g d ≤ g (d+1)) (d : ℕ) :
    d*2^d ≤ g d := by
  induction d with
  | zero => simp
  | succ d ih =>
    refine le_trans ?_ (cost d)
    rw [pow_succ]
    nlinarith

theorem positive {α : Type} {a b : α} (ne : a ≠ b) (P S : List α) {c n : ℕ}
    (d : Script unequal opening (P++a::S) (P++b::S) c n) : 0 < c := by
  by_contra! z
  have e := zero_iff d (by omega)
  simp [ne] at e

end TraceCost
