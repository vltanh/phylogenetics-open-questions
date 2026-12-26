module
public import Mathlib.Tactic
@[expose] public section
-- BEGIN SHARED DEFINITIONS
namespace WeightedCleaning

/-- The index of the taxon paired with taxon 0, on an ordered four-set. -/
def demand (x : Fin 4 → Bool) : Option (Fin 3) :=
  if x 0 = x 1 ∧ x 2 = x 3 ∧ x 0 ≠ x 2 then some 0
  else if x 0 = x 2 ∧ x 1 = x 3 ∧ x 0 ≠ x 1 then some 1
  else if x 0 = x 3 ∧ x 1 = x 2 ∧ x 0 ≠ x 1 then some 2 else none

/-- Three possible observations on a conflicting row: fail the first, the second, or both. -/
def Costs : List ℕ → ℕ → ℕ → Prop
  | [], a, b => a = 0 ∧ b = 0
  | w :: ws, a, b => ∃ x y, Costs ws x y ∧
    ((a = x+w ∧ b = y) ∨ (a = x ∧ b = y+w) ∨ (a = x+w ∧ b = y+w))

def Reach : List ℕ → ℕ → Prop
  | [], a => a = 0
  | w :: ws, a => Reach ws a ∨ ∃ b, Reach ws b ∧ a = b+w

def Confused (ws : List ℕ) (s t : ℕ) : Prop :=
  ∃ a b, Costs ws a b ∧ a ≤ s ∧ b ≤ t

end WeightedCleaning
-- END SHARED DEFINITIONS

namespace WeightedCleaningChallenge
open WeightedCleaning

/-- Theorem 1. -/
theorem four_cells : ∀ x y : Fin 4 → Bool,
    (∃ a b, demand x = some a ∧ demand y = some b ∧ a ≠ b) ↔
      Function.Injective (fun i => (x i,y i)) := by
  sorry

/-- Theorem 1. -/
theorem reach_bound (ws : List ℕ) (a : ℕ) (h : Reach ws a) : a ≤ ws.sum := by
  sorry

/-- Theorem 1. -/
theorem realize_load (ws : List ℕ) (a : ℕ) (h : Reach ws a) : Costs ws a (ws.sum-a) := by
  sorry

/-- Theorem 1. -/
theorem pareto_lower (ws : List ℕ) (a b : ℕ) (h : Costs ws a b) :
    ∃ z, Reach ws z ∧ z ≤ a ∧ ws.sum-z ≤ b := by
  sorry

/-- Theorem 1. -/
theorem interval_test (ws : List ℕ) (s t : ℕ) :
    Confused ws s t ↔ ∃ z, Reach ws z ∧ ws.sum-t ≤ z ∧ z ≤ s := by
  sorry

/-- Theorem 4. -/
theorem half_test (ws : List ℕ) (t : ℕ) (even : ws.sum=2*t) :
    Confused ws t t ↔ Reach ws t := by
  sorry

/-- Theorem 2. -/
theorem compatible_family {Split Data : Type*} (bad : Split → Split → Prop)
    (pass : Data → Split → Prop) :
    (∀ q a b, pass q a → pass q b → ¬bad a b) ↔
      ∀ a b, bad a b → ¬∃ q, pass q a ∧ pass q b := by
  sorry

end WeightedCleaningChallenge
