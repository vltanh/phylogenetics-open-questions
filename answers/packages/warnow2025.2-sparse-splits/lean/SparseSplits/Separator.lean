module
public import SparseSplits.Ring
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SparseSplits
open Finset Filter
open scoped Classical

/-- A nontrivial bridge has distinct taxa on each side. -/
def interior (n : ℕ) (B : Finset ℕ) : Prop :=
  (∃ x < n, ∃ y < n, x ≠ y ∧ x ∈ B ∧ y ∈ B) ∧
  (∃ x < n, ∃ y < n, x ≠ y ∧ x ∉ B ∧ y ∉ B)

def varies (n : ℕ) (S B : Finset ℕ) : Prop :=
  (∃ x < n, x ∈ S ∧ x ∈ B) ∧ (∃ x < n, x ∉ S ∧ x ∈ B)

/-- A split profile records a partition respected by every split or a marked ring. -/
def profile (n : ℕ) (D : Finset ℕ → Prop) (ring : (ℕ → ℕ) → Prop) : Prop :=
  (∃ B, interior n B ∧ ∀ S, D S → ¬crosses S B n) ∨
  ∃ p, Layout n p ∧ ring p ∧ ∀ S, D S → interior n S → stepCut n p S

end SparseSplits
