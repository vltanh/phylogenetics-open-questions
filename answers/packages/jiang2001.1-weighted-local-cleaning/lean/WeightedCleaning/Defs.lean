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
