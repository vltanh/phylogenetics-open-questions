module
public import PDCoverage.Published
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PDCoverage
open Finset
open scoped Classical

theorem sameNonempty {A C : Type*} [DecidableEq A] [DecidableEq C]
    (P : Finset A) (c : A → C) (a : A) (ha : a ∈ P) :
    1 ≤ (sameCategory P c a).card ∧ (sameCategory P c a).card ≤ P.card :=
  ⟨card_pos.mpr ⟨a,by simp [sameCategory,ha]⟩,card_le_card (filter_subset _ _)⟩

theorem heldStep {A C : Type*} [DecidableEq A] [DecidableEq C]
    (P : Finset A) (c : A → C) (m : ℕ) (fit : m+1 < P.card) :
    heldOutCoverage P c m ≤ heldOutCoverage P c (m+1) := by
  rw [held_out_coverage,held_out_coverage]
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro a ha
  exact ratioDrop _ _ _ (Nat.sub_le_sub_left (sameNonempty P c a ha).1 _) (by omega)

theorem lastHeld {A C : Type*} [DecidableEq A] [DecidableEq C]
    (P : Finset A) (c : A → C) :
    heldOutCoverage P c (P.card-1) = 1 - (atCount P c 1:ℚ)/P.card := by
  rw [held_out_coverage]
  congr 2
  unfold atCount
  rw [← sum_boole]
  apply sum_congr rfl
  intro a ha
  have d := sameNonempty P c a ha
  split
  · rename_i t
    simp [t]
  rename_i t
  have e : P.card - (sameCategory P c a).card < P.card - 1 := by omega
  simp [Nat.choose_eq_zero_of_lt e]

theorem monotoneAxis {A C : Type*} [DecidableEq A] [DecidableEq C]
    (P : Finset A) (c : A → C) : Monotone (axis P c) := by
  apply monotone_nat_of_le_succ
  intro m
  unfold axis
  by_cases a : m+1 < P.card
  · rw [ite_eq_left a,ite_eq_left (show m < P.card by omega)]
    exact heldStep P c m a
  rw [ite_eq_right a]
  split
  · rw [show m = P.card-1 by omega,lastHeld]
    exact (endBounds _ _ _).1
  exact le_rfl

theorem emptyObserved {A C : Type*} [DecidableEq A] [DecidableEq C]
    (P : Finset A) (c : A → C) (h : P.Nonempty) : axis P c 0 = 0 := by
  have a : 0 < P.card := card_pos.mpr h
  have b : (P.card:ℚ) ≠ 0 := by positivity
  simp [axis,a,held_out_coverage,b]

theorem fullSample {A : Type*} [DecidableEq A] (P : Finset A) (f : Finset A → ℚ) :
    average P P.card f = f P := by
  have u : P.powersetCard P.card = {P} := by
    ext S
    rw [mem_powersetCard,mem_singleton]
    exact ⟨fun h => eq_of_subset_of_card_le h.1 h.2.ge,by rintro rfl; simp⟩
  simp [average,u]

end PDCoverage
