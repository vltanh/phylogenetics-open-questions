module
public import GapJoin.Defs
import Mathlib.Tactic.Ring

public section
namespace GapJoin

theorem pairs_nil_left {α β} (f : α → β → Nat) (ys : List β) : pairs f [] ys = 0 := rfl
theorem pairs_nil_right {α β} (f : α → β → Nat) (xs : List α) : pairs f xs [] = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [pairs]

theorem pairs_cons_left {α β} (f : α → β → Nat) (x : α) (xs : List α) (ys : List β) :
    pairs f (x::xs) ys = (ys.map (f x)).sum + pairs f xs ys := by simp [pairs]

theorem pairs_cons_right {α β} (f : α → β → Nat) (xs : List α) (y : β) (ys : List β) :
    pairs f xs (y::ys) = (xs.map (fun x => f x y)).sum + pairs f xs ys := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih => simp [pairs_cons_left, ih]; omega

private theorem all_greater (a : Row) (ys : List Row) (h : ∀ b ∈ ys, a.right < b.right) :
    (ys.map (rightCost a)).sum = a.wt * mass ys := by
  induction ys with
  | nil => simp [mass]
  | cons y ys ih =>
    have hy := h y (by simp)
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp [rightCost, hy, mass, Nat.mul_add] at ht ⊢
    exact ht

private theorem all_le (b : Row) (xs : List Row) (h : ∀ a ∈ xs, b.right ≤ a.right) :
    (xs.map (fun x => rightCost x b)).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simpa [rightCost, Nat.not_lt.mpr hx] using ht

/-- Linear sweep on sorted lists computes all strict right-rank pairs. -/
theorem sweep_spec (xs ys : List Row) (seen : Nat) (sx : Sorted xs) (sy : Sorted ys) :
    (sweep xs ys seen).1 = seen * mass ys + pairs rightCost xs ys ∧
    (sweep xs ys seen).2 ≤ xs.length + ys.length := by
  induction xs, ys, seen using sweep.induct with
  | case1 ys seen => simp [sweep, pairs]
  | case2 a xs seen => simp [sweep, mass, pairs_nil_right]
  | case3 a xs b ys seen h ih =>
    have hsy := List.pairwise_cons.mp sy
    have hsx := List.pairwise_cons.mp sx
    obtain ⟨eqv, bound⟩ := ih hsx.2 sy
    have valid : ∀ v ∈ b::ys, a.right < v.right := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | ht
      · exact h
      · exact Nat.lt_of_lt_of_le h (hsy.1 _ ht)
    simp only [sweep.eq_3, ite_eq_left h, eqv, pairs_cons_left, all_greater a _ valid, List.length_cons]
    constructor
    · ring
    · simp only [List.length_cons] at bound
      omega
  | case4 a xs b ys seen h ih =>
    have hsy := List.pairwise_cons.mp sy
    have hsx := List.pairwise_cons.mp sx
    obtain ⟨eqv, bound⟩ := ih sx hsy.2
    have valid : ∀ v ∈ a::xs, b.right ≤ v.right := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | ht
      · omega
      · exact (Nat.le_of_not_gt h).trans (hsx.1 _ ht)
    simp only [sweep.eq_3, ite_eq_right h, eqv, pairs_cons_right, all_le b _ valid]
    simp only [mass, List.map_cons, List.sum_cons, Nat.zero_add, List.length_cons] at bound ⊢
    constructor
    · ring
    · omega
end GapJoin
