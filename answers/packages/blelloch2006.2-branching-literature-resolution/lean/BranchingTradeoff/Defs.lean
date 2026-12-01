import Mathlib

set_option autoImplicit false

namespace BranchingTradeoff

/-- The exact shifted Pascal envelope. Coordinates are residual penalty and
unidentified multiple-mutating characters, respectively. -/
def shiftedCost (b c : ℕ) : ℚ :=
  if b = 0 then 2
  else if c = 0 then (18 : ℚ) ^ b + 1
  else shiftedCost (b - 1) c + shiftedCost b (c - 1)
termination_by b + c
decreasing_by all_goals omega

def cost (b c : ℕ) : ℚ := shiftedCost b c - 1

/-- A precisely specified normalized recurrence, including its axis bounds.
This is a recurrence predicate, not a definition of phylogenetic correctness. -/
def Admissible (F : ℕ → ℕ → ℚ) : Prop :=
  (∀ c, F 0 c ≤ 1) ∧
  (∀ b, F b 0 ≤ (18 : ℚ) ^ b) ∧
  (∀ b c, F (b + 1) (c + 1) ≤
    max ((18 : ℚ) ^ (b + 1)) (F b (c + 1) + F (b + 1) c + 1))

def potential (b c : ℕ) : ℚ := (18 : ℚ) ^ b * (18 / 17 : ℚ) ^ c

def errorBudget (b c : ℕ) : ℚ := 3 * (2 : ℚ) ^ b * (36 / 17 : ℚ) ^ c

end BranchingTradeoff
