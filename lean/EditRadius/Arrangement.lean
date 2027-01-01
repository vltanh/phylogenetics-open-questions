module

public import EditRadius.Distance
public import EditRadius.Copies

@[expose] public noncomputable section

namespace EditRadius

open Finset

private theorem powers_distance (u : Word) (a b : ℕ) :
    lev (copies u a) (copies u b) = Nat.dist (u.length*a) (u.length*b) := by
  have len (n : ℕ) : (copies u n).length = u.length*n := by
    simp [copies, Nat.mul_comm]
  have ordered (i j : ℕ) (h : i ≤ j) :
      lev (copies u i) (copies u j) = Nat.dist (u.length*i) (u.length*j) := by
    have sub : (copies u i).Sublist (copies u j) := by
      rw [← Nat.add_sub_of_le h, ← copies_append]
      exact List.sublist_append_left ..
    have eq := (length_tight _ _).mpr sub
    rw [len, len] at eq
    unfold Nat.dist
    omega
  rcases le_total a b with h | h
  · exact ordered a b h
  rw [lev_symm, Nat.dist_comm]
  exact ordered b a h

private theorem layout_bounds {q : ℕ} {U A : Fin q → Word} (E : ℕ)
    {s : Finset (Fin q)} {X : Word} {Z : (Fin q → ℕ) → Word} (h : Layout U A s X Z) :
    (∀ c, lev X (restrictTo Z E c) ≤ ∑ i ∈ s, gapFee U A E i (c i)) ∧
    (∀ c e, lev (restrictTo Z E c) (restrictTo Z E e) ≤ ∑ i ∈ s, jump U E i (c i) (e i)) := by
  induction h with
  | fixed x =>
    have eq : lev x x = 0 := Nat.eq_zero_of_le_zero ((lev_iff ..).mpr (Path.refl x 0))
    simp [restrictTo, eq]
  | piece i =>
    constructor
    · intro c
      rw [sum_singleton]
      exact le_rfl
    · intro c e
      rw [sum_singleton]
      exact (powers_distance (U i) (c i).val (e i).val).le
  | cat disj _ _ left right =>
    constructor
    · intro c
      rw [sum_union disj]
      exact (lev_append ..).trans (Nat.add_le_add (left.1 c) (right.1 c))
    · intro c e
      rw [sum_union disj]
      exact (lev_append ..).trans (Nat.add_le_add (left.2 c e) (right.2 c e))

/-- **Equation 9** (`eq:layout`). Comparison words of a layout satisfy the placement and pairwise distance inequalities. -/
theorem arrange {q : ℕ} (U A : Fin q → Word) (E : ℕ) (X : Word)
    (Z : (Fin q → ℕ) → Word) (h : Layout U A univ X Z) :
    (∀ c, lev X (restrictTo Z E c) ≤ penalty (gapFee U A E) c) ∧
    (∀ c e, lev (restrictTo Z E c) (restrictTo Z E e) ≤ travel (jump U E) c e) := by
  exact layout_bounds E h

end EditRadius
