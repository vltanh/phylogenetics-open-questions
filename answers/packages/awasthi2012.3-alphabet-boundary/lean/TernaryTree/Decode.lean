module
public import TernaryTree.Final
@[expose] public noncomputable section
namespace TernaryTree
open Finset

theorem decode {I A R : Type} [Fintype I] [DecidableEq A] [DecidableEq R]
    (g : (I → A) → R) (x y : I → A) :
    (if g x = g y then 0 else 1) ≤ Hamming x y := by
  by_cases h : g x = g y
  · simp [h]
  rw [ite_eq_right h]
  have ne : x ≠ y := fun v => h (congrArg g v)
  obtain ⟨i,e⟩ := Function.ne_iff.mp ne
  unfold Hamming
  apply le_trans _ (single_le_sum (f := fun j => if x j = y j then 0 else (1:ℕ))
    (fun _ _ => Nat.zero_le _) (mem_univ i))
  simp [e]

theorem search_bound (b q r excess extra before after : ℕ) (hr : 1 ≤ r)
    (pen : excess ≤ q) (big : extra ≤ (r-1)*q)
    (bound : before ≤ b + 2*(7*excess+extra)*(2*excess+2*(7*excess+extra)))
    (drop : after ≤ before) :
    after ≤ b + 4*(r+6)*(r+7)*q^2 := by
  have eq : (r-1)*q+q = r*q := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hr]
  have h : 7*excess+extra ≤ (r+6)*q := by rw [Nat.add_mul]; omega
  have g : 2*excess+2*(7*excess+extra) ≤ 2*((r+7)*q) := by
    rw [Nat.add_mul] at h ⊢
    omega
  apply (drop.trans bound).trans
  apply Nat.add_le_add_left
  calc
    _ ≤ 2*((r+6)*q)*(2*((r+7)*q)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) g
    _ = _ := by ring

end TernaryTree
