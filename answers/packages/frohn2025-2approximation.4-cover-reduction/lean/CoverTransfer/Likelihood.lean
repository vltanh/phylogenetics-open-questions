module

public import CoverTransfer.CladeDefs

set_option autoImplicit false

@[expose] public section

namespace CoverTransfer

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

theorem jointRatio (W m a b t : ℕ) (positive : 1 ≤ W) (diff : a + t ≤ b) (bound : b ≤ m) :
    W ^ t * W ^ (m - b) ≤ W ^ (m - a) := by
  rw [← pow_add]
  exact Nat.pow_le_pow_right positive (by omega)

theorem summedLikelihood {A : Type} [Fintype A] (W m : ℕ) (positive : 1 ≤ W)
    (cost : A → ℕ) (a : A) (least : ∀ b, cost a ≤ cost b) :
    W ^ (m - cost a) ≤ evidenceWeight W m cost ∧
      evidenceWeight W m cost ≤ Fintype.card A * W ^ (m - cost a) := by
  constructor
  · exact single_le_sum (f := fun b => W ^ (m-cost b)) (fun _ _ => Nat.zero_le _) (mem_univ a)
  have t := sum_le_sum (s := univ) (fun b _ => Nat.pow_le_pow_right positive
    (show m - cost b ≤ m - cost a from Nat.sub_le_sub_left (least b) m))
  simpa [evidenceWeight] using t

theorem likelihoodGap {A B : Type} [Fintype A] [Fintype B]
    (W m C : ℕ) (large : C * Fintype.card B < W)
    (x : A → ℕ) (y : B → ℕ) (a : A) (b : B)
    (bestX : ∀ i, x a ≤ x i) (bestY : ∀ i, y b ≤ y i) (bound : y b ≤ m)
    (lower : x a < y b) :
    C * evidenceWeight W m y < evidenceWeight W m x := by
  have pos : 1 ≤ W := by omega
  have lo := (summedLikelihood W m pos x a bestX).1
  have hi := (summedLikelihood W m pos y b bestY).2
  have mul := jointRatio W m (x a) (y b) 1 pos lower bound
  rw [pow_one] at mul
  refine lt_of_le_of_lt (Nat.mul_le_mul_left C hi) ?_
  rw [← Nat.mul_assoc]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right large (Nat.pow_pos pos)) (mul.trans lo)

end
end CoverTransfer
