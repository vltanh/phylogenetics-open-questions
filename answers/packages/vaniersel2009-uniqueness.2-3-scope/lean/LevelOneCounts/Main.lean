module

public import LevelOneCounts.Defs

@[expose] public section

namespace LevelOneCounts

private noncomputable def role {n roles : ℕ} (a : Allocation n roles) (x : Fin n) :
    Option (Fin roles) := by
  classical
  exact if h : ∃ i, x ∈ a.val i then some (Classical.choose h) else none

private theorem role_eq_some_iff {n roles : ℕ} (a : Allocation n roles)
    (x : Fin n) (i : Fin roles) : role a x = some i ↔ x ∈ a.val i := by
  classical
  unfold role
  split
  next h =>
    simp only [Option.some.injEq]
    constructor
    · rintro rfl
      exact Classical.choose_spec h
    · exact a.property (Classical.choose_spec h)
  next h =>
    simp only [reduceCtorEq, false_iff]
    exact fun hi => h ⟨i, hi⟩

/-- The role assignment determines all the parts, with one extra role for absence. -/
theorem allocation_bound (n roles : ℕ) :
    Nat.card (Allocation n roles) ≤ (roles + 1) ^ n := by
  classical
  have hinj : Function.Injective (role (n := n) (roles := roles)) := by
    intro a b hab
    apply Subtype.ext
    funext i
    ext x
    rw [← role_eq_some_iff, ← role_eq_some_iff, congrFun hab x]
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun] using Nat.card_le_card_of_injective _ hinj

/-- The bottom and the two side sets encode gall-root transitions.
The bottom, first group and tail encode side transitions. -/
theorem gall_transition_bound (n : ℕ) :
    Nat.card (Allocation n 3) ≤ 4 ^ n := by
  exact allocation_bound n 3

/-- A side state can be encoded by the disjoint bottom and visible sets. -/
theorem gall_state_bound (n : ℕ) :
    Nat.card (Allocation n 2) ≤ 3 ^ n := by
  exact allocation_bound n 2

/-- The subset-sum preprocessing term fits the transition bound. -/
theorem preprocessing_bound (n : ℕ) : n * 2 ^ n ≤ 4 ^ n := by
  have hn : n ≤ 2 ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hp : 0 < 2 ^ n := Nat.two_pow_pos n
      rw [pow_succ]
      omega
  calc
    n * 2 ^ n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ hn
    _ = 4 ^ n := by
      rw [← mul_pow]
      rfl

end LevelOneCounts
