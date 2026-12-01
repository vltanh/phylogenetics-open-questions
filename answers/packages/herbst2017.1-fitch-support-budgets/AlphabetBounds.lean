import SupportBudgets
import FitchSupport.Odd
import Mathlib.Tactic

namespace SupportBudgets
open FitchSupport

theorem height_mono_states {r q : ℕ} (le : r≤q) (k : ℕ) : height r k ≤ height q k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [height]
    | succ n =>
      rw [height,height]
      apply Finset.sup_le
      intro i hi
      apply le_trans _ (Finset.le_sup (f:=fun j : Fin (n+1) =>
        join q (height q j.val) (height q (n-j.val))) hi)
      have l := ih i.val i.isLt
      have rr := ih (n-i.val) (by omega)
      dsimp only
      unfold join
      omega

private theorem join_bound (r a b : ℕ) : 2*join r a b ≤ a+b+r+1 := by
  unfold join; omega

/-- Every affine piece of the upper envelope bounds the inverse threshold. -/
theorem supporting_upper (r k d : ℕ) :
    2*(2^d)*height r k+(r+1)*2^d ≤ (r+1)*(d*2^d+(k+1)) := by
  induction k using Nat.strong_induction_on generalizing d with
  | h k ih =>
    cases k with
    | zero =>
      rw [height]
      cases d with
      | zero => simp
      | succ u =>
        have p : 2^(u+1) ≤ (u+1)*2^(u+1)+1 := by rw [Nat.add_mul,one_mul]; omega
        simpa using Nat.mul_le_mul_left (r+1) p
    | succ n =>
      rw [height]
      obtain ⟨i,_,atMax⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin (n+1)))
        Finset.univ_nonempty (fun j : Fin (n+1) => join r (height r j.val) (height r (n-j.val)))
      rw [atMax]
      have joint := join_bound r (height r i.val) (height r (n-i.val))
      have size : (i.val+1)+((n-i.val)+1)=n+2 := by have := i.isLt; omega
      cases d with
      | zero =>
        have left := ih i.val i.isLt 0
        have right := ih (n-i.val) (by omega) 0
        simp only [pow_zero,mul_one,zero_mul,zero_add] at *
        have sizes := congrArg (fun j : ℕ => (r+1)*j) size
        nlinarith only [left,right,joint,sizes, Nat.zero_le ((r+1)*n)]
      | succ d =>
        have left := ih i.val i.isLt d
        have right := ih (n-i.val) (by omega) d
        have scaled := Nat.mul_le_mul_left (2*2^d) joint
        have sizes := congrArg (fun j : ℕ => (r+1)*j) size
        rw [pow_succ]
        nlinarith only [left,right,scaled,sizes]

/-- The odd-alphabet realization lower-bounds even thresholds at all budgets. -/
theorem dyadic_lower (p d t : ℕ) (hp : 0<p) (ht : t<2^d) :
    p*d + p*t/(2^d) ≤ height (2*p) (2^d+t-1) := by
  let u := p*t/2^d
  have pos : 0<(2:ℕ)^d := pow_pos (by decide) _
  have small : u<p := (Nat.div_lt_iff_lt_mul pos).2 (by simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left ht hp)
  have cost : oddCount p (p*d+u) ≤ 2^d+t := by
    unfold oddCount chord
    apply (ceilDiv_le_iff_le_mul hp).2
    have div : (p*d+u)/p=d := by simp [Nat.mul_add_div hp,Nat.div_eq_of_lt small]
    have rem : (p*d+u)%p=u := by simp [Nat.mod_eq_of_lt small]
    rw [div,rem]
    have low := Nat.div_mul_le_self (p*t) (2^d)
    change u*2^d ≤ p*t at low
    nlinarith only [low]
  have budgets : 2^d+t-1+1=2^d+t := by omega
  refine le_trans ?_ (height_mono_states (r:=2*p-1) (q:=2*p) (Nat.sub_le _ _) _)
  apply (cutoff (r:=2*p-1) (by omega) (odd_law hp) (2^d+t-1) _).mp
  rwa [budgets]

end SupportBudgets
