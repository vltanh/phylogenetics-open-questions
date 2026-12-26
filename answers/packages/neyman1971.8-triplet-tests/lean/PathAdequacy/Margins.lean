module
public import PathAdequacy.Exchange
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PathAdequacy
open Finset
open scoped Classical

variable {n m : ℕ}

theorem elsewhere (j k : Fin n) (ne : k ≠ j) (i l : Fin m) (x : Sample n m)
    (a : span j (x i)) (b : loopAt j (x l)) :
    let y := swapEnds i l x
    tally (span k) y = tally (span k) x ∧
    tally (loopAt k) y = tally (loopAt k) x ∧
    tally (into k) y = tally (into k) x ∧
    tally (fromAt k) y = tally (fromAt k) x := by
  intro y
  have tr := transfer i l x (apart j i l x a b)
  have yi : swapEnds i l x i = ((x i).1,j) := by simp [swapEnds,b.2]
  have yl : swapEnds i l x l = (j,(x i).2) := by simp [swapEnds,b.1]
  have fix (p : Obs n → Prop)
      (h : (if p (x i) then (1:ℕ) else 0) + (if p (x l) then 1 else 0) =
        (if p ((x i).1,j) then 1 else 0) + (if p (j,(x i).2) then 1 else 0)) :
      tally p y = tally p x := by
    have e := tr p
    dsimp only at e
    rw [yi,yl,add_assoc,add_assoc (tally p _),← h] at e
    exact (Nat.add_right_cancel e).symm
  have h1 := a.1
  have h2 := a.2
  refine ⟨fix _ ?_,fix _ ?_,fix _ ?_,fix _ ?_⟩ <;>
    rcases lt_or_gt_of_ne ne with lt|lt
  all_goals first
    | simp [span,loopAt,into,fromAt,b.1,b.2,lt,lt.not_gt,ne.symm,lt.trans h2,(lt.trans h2).ne']
    | simp [span,loopAt,into,fromAt,b.1,b.2,lt,lt.not_gt,ne.symm,h1.trans lt,(h1.trans lt).ne]

theorem same_margins (j : Fin n) (i l : Fin m) (x : Sample n m)
    (a : span j (x i)) (b : loopAt j (x l)) (k : Fin n) :
    let y := swapEnds i l x
    before k y = before k x ∧ after k y = after k x ∧ occupies k y = occupies k x := by
  intro y
  simp only [before,after,occupies,y]
  by_cases h : k = j
  · subst k
    obtain ⟨p,q,r,s⟩ := shifted j i l x a b
    omega
  obtain ⟨p,q,r,s⟩ := elsewhere j k h i l x a b
  simp [p,q,r,s]

theorem tally_mul (F : Sample n m → ℝ) (p q : Obs n → Prop) :
    (∑ x, F x * tally p x * tally q x) =
    ∑ i, ∑ l, ∑ x, if p (x i) ∧ q (x l) then F x else 0 := by
  conv_rhs => enter [2,i]; rw [sum_comm]
  rw [sum_comm (f := fun i x => ∑ l, if p (x i) ∧ q (x l) then F x else 0)]
  apply sum_congr rfl
  intro x _
  simp only [tally,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro l _
  by_cases a : p (x i) <;> by_cases b : q (x l) <;> simp [a,b]

end PathAdequacy
