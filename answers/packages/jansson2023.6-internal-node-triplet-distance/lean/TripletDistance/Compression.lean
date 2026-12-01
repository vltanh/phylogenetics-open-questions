import TripletDistance.Defs

namespace TripletDistance
open scoped BigOperators

variable {L I J : Type*} [Fintype L] [Fintype I] [Fintype J]
  [DecidableEq L] [DecidableEq I] [DecidableEq J]

theorem sum_weighted_fibres (p : L → I) (f : L → ℚ) (g : I → ℚ) :
    (∑ a, g a * ∑ x, if p x = a then f x else 0) = ∑ x, g (p x) * f x := by
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  simp [eq_comm]

theorem double_zeta_atoms (p : L → I) (q : L → J) (f : L → ℚ)
    (g : I → ℚ) (h : J → ℚ) :
    zetaTable g h (atomTable p q f) = ∑ x, g (p x) * h (q x) * f x := by
  have inner (a : I) :
      (∑ b, h b * atomTable p q f a b) =
      ∑ x, h (q x) * (if p x = a then f x else 0) := by
    have reorder (x : L) (b : J) :
        (if p x = a then (if q x = b then f x else 0) else 0) =
        (if q x = b then (if p x = a then f x else 0) else 0) := by
      split_ifs <;> rfl
    simp only [atomTable, reorder]
    exact sum_weighted_fibres q (fun x => if p x = a then f x else 0) h
  unfold zetaTable
  simp_rw [inner, mul_ite, mul_zero]
  rw [sum_weighted_fibres p (fun x => h (q x) * f x) g]
  apply Finset.sum_congr rfl
  intro x hx
  ring

/-- Apply this with ancestor indicators and powers 1 and 2 of the leaf weights. -/
theorem subtree_intersection_from_parents (p : L → I) (q : L → J)
    (A : I → Prop) (B : J → Prop) [DecidablePred A] [DecidablePred B]
    (f : L → ℚ) :
    zetaTable (fun a => if A a then 1 else 0)
      (fun b => if B b then 1 else 0) (atomTable p q f) =
    ∑ x, if A (p x) ∧ B (q x) then f x else 0 := by
  rw [double_zeta_atoms]
  apply Finset.sum_congr rfl
  intro x hx
  split_ifs <;> simp_all

theorem internal_child_sum (root : I) (parent : I → I) :
    (∑ u, (internalChildren root parent u).card) = Fintype.card I - 1 := by
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ.erase root) (Finset.univ : Finset I) parent
  simpa [internalChildren] using h

theorem loop_charge_product (d : I → ℕ) (e : J → ℕ) :
    loopCharge d e =
      (Fintype.card I + ∑ u, d u) * (Fintype.card J + ∑ v, e v) := by
  rw [loopCharge, ← Fintype.sum_mul_sum]
  simp [Finset.sum_add_distrib]

theorem internal_loop_charge (root1 : I) (root2 : J)
    (p : I → I) (q : J → J) :
    loopCharge (fun u => (internalChildren root1 p u).card)
      (fun v => (internalChildren root2 q v).card) =
    (2 * Fintype.card I - 1) * (2 * Fintype.card J - 1) := by
  have hi : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨root1⟩
  have hj : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨root2⟩
  rw [loop_charge_product, internal_child_sum, internal_child_sum]
  have ei : Fintype.card I + (Fintype.card I - 1) = 2 * Fintype.card I - 1 := by omega
  have ej : Fintype.card J + (Fintype.card J - 1) = 2 * Fintype.card J - 1 := by omega
  rw [ei, ej]

theorem internal_loop_bound (root1 : I) (root2 : J)
    (p : I → I) (q : J → J) :
    loopCharge (fun u => (internalChildren root1 p u).card)
      (fun v => (internalChildren root2 q v).card) ≤
      4 * Fintype.card I * Fintype.card J := by
  rw [internal_loop_charge root1 root2 p q]
  calc
    _ ≤ (2 * Fintype.card I) * (2 * Fintype.card J) :=
      Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    _ = _ := by ring

end TripletDistance
