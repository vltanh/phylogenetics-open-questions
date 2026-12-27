module
public import LocationMetric.StartFee
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LocationMetric
open Finset
open scoped ENNReal NNReal

variable {X : Type} [DecidableEq X]

theorem startup (D : X → X → ℝ≥0) (diag : ∀ x, D x x = 0) (c : ℝ≥0) :
    (∀ x y z, billed D c x z ≤ billed D c x y + billed D c y z) ↔
    (∀ x y z, D x z - (D x y + D y z) ≤ c) := by
  constructor
  · intro tri x y z
    by_cases a : x = y
    · subst y; simp [diag]
    by_cases b : y = z
    · subst z; simp [diag]
    by_cases e : x = z
    · subst z; simp [diag]
    have h := tri x y z
    simp only [billed,e,a,b,ite_false] at h
    rw [tsub_le_iff_right]
    apply le_of_add_le_add_right (a := c)
    convert h using 1
    ac_rfl
  · intro bound x y z
    by_cases a : x = y
    · subst y; simp [billed]
    by_cases b : y = z
    · subst z; simp [billed]
    by_cases e : x = z
    · subst z; simp [billed]
    simp only [billed,e,a,b,ite_false]
    have h := tsub_le_iff_right.mp (bound x y z)
    convert add_le_add h (le_refl c) using 1
    ac_rfl

theorem sharp [Fintype X] (D : X → X → ℝ≥0) (diag : ∀ x, D x x = 0) (c : ℝ≥0) :
    (∀ x y z, billed D c x z ≤ billed D c x y + billed D c y z) ↔ defect D ≤ c := by
  simp only [startup D diag,defect,Finset.sup_le_iff,mem_univ,forall_const]

theorem billed_max (D : X → X → ℝ≥0) (c : ℝ≥0) (x y : X) :
    billed (fun i j => max (D i j) (D j i)) c x y =
      max (billed D c x y) (billed D c y x) := by
  by_cases h : x = y
  · subst y; simp [billed]
  · simp [billed,h,Ne.symm h,max_add_add_right]

end LocationMetric
