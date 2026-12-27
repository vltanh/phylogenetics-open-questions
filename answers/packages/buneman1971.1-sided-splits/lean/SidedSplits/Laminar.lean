module
public import SidedSplits.Core
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SidedSplits
open Finset
open scoped Classical

variable {X : Type} [DecidableEq X] [Fintype X]

private lemma shared_below_height (w : Finset X → ℝ) (hw : ∀ A, 0 ≤ w A)
    (x y : X) : sharedAt w x y ≤ height w := by
  have h : totalAt w x ≤ height w :=
    le_csSup (Set.finite_range (totalAt w)).bddAbove (Set.mem_range_self x)
  refine le_trans ?_ h
  apply sum_le_sum
  intro A _
  by_cases hx : x ∈ A
  · by_cases hy : y ∈ A <;> simp [hx, hy, hw A]
  simp [hx]

/-- Positive clusters containing a common taxon give nested pair families. -/
private lemma nested_pairs (w : Finset X → ℝ)
    (lam : ∀ A C, 0 < w A → 0 < w C → (A ∩ C).Nonempty → A ⊆ C ∨ C ⊆ A)
    (x y z : X) :
    (∀ A, 0 < w A → x ∈ A → z ∈ A → y ∈ A) ∨
    (∀ A, 0 < w A → y ∈ A → z ∈ A → x ∈ A) := by
  by_contra! h
  obtain ⟨⟨A,ha,hx,hz,hny⟩,⟨C,hc,hy,hz',hnx⟩⟩ := h
  rcases lam A C ha hc ⟨z,mem_inter.mpr ⟨hz,hz'⟩⟩ with sub | sub
  · exact hnx (sub hx)
  exact hny (sub hy)

private lemma shared_compare (w : Finset X → ℝ) (hw : ∀ A, 0 ≤ w A)
    (x y z : X) (sub : ∀ A, 0 < w A → x ∈ A → z ∈ A → y ∈ A) :
    sharedAt w x z ≤ sharedAt w x y := by
  apply sum_le_sum
  intro A _
  by_cases h : x ∈ A ∧ z ∈ A
  · rcases (hw A).eq_or_lt with zero | pos
    · simp [← zero]
    have hy := sub A pos h.1 h.2
    simp [h.1,h.2,hy]
  rw [ite_eq_right h]
  split
  · exact hw _
  exact le_rfl

private lemma shared_bound (w : Finset X → ℝ) (hw : ∀ A, 0 ≤ w A)
    (lam : ∀ A C, 0 < w A → 0 < w C → (A ∩ C).Nonempty → A ⊆ C ∨ C ⊆ A)
    (x y z : X) :
    min (sharedAt w x z) (sharedAt w y z) ≤ sharedAt w x y := by
  rcases nested_pairs w lam x y z with h | h
  · exact min_le_of_left_le (shared_compare w hw x y z h)
  have e : sharedAt w y x = sharedAt w x y := by simp [sharedAt, and_comm]
  exact min_le_of_right_le ((shared_compare w hw y x z h).trans_eq e)

/-- The shared weight of a pair is at least the smaller shared weight
of its pairs with a third taxon. Subtracting from the common height gives Ultra. -/
theorem laminar_ultra (w : Finset X → ℝ) (hw : ∀ A, 0 ≤ w A)
    (lam : ∀ A C, 0 < w A → 0 < w C → (A ∩ C).Nonempty → A ⊆ C ∨ C ⊆ A) :
    Ultra (reconstructionUsing w 1) := by
  intro x y z
  simp only [reconstructionUsing,sub_self,zero_div,zero_mul,zero_add,one_mul]
  by_cases hxy : x = y
  · rw [ite_eq_left hxy]
    apply le_max_of_le_left
    split
    · exact le_rfl
    exact sub_nonneg.mpr (shared_below_height w hw x z)
  rw [ite_eq_right hxy]
  by_cases hx : x = z
  · subst z
    have h : sharedAt w y x = sharedAt w x y := by simp [sharedAt, and_comm]
    rw [ite_eq_right (Ne.symm hxy),h]
    exact le_max_right _ _
  by_cases hy : y = z
  · subst z
    rw [ite_eq_right hxy]
    exact le_max_left _ _
  rw [ite_eq_right hx,ite_eq_right hy]
  rcases min_le_iff.mp (shared_bound w hw lam x y z) with h | h
  · exact le_max_of_le_left (sub_le_sub_left h _)
  exact le_max_of_le_right (sub_le_sub_left h _)

end SidedSplits
