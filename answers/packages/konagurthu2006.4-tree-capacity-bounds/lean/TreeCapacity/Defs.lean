import Mathlib

set_option autoImplicit false

namespace TreeCapacity

open scoped BigOperators

def Loads {R E : Type*} [Fintype R] [DecidableEq E]
    (support : R → Finset E) (weight : R → ℝ) (e : E) : ℝ :=
  ∑ r, if e ∈ support r then weight r else 0

def CapacityFeasible {R E : Type*} [Fintype R] [DecidableEq E]
    (support : R → Finset E) (weight : R → ℝ) : Prop :=
  (∀ r, 0 ≤ weight r) ∧ ∀ e, Loads support weight e ≤ 1

def Preserves {A V : Type*}
    (project : A → ℕ → Set V) (admitted : ℕ → Set V)
    (score : A → ℝ) (U : ℝ) (level : ℕ) : Prop :=
  ∀ alignment, score alignment ≤ U → project alignment level ⊆ admitted level

abbrev Rows (n : ℕ) := Finset (Fin n)

def subjectPairs (n : ℕ) : Finset (Rows n) := Finset.powersetCard 2 Finset.univ

def starPairCost (S : Rows 4) : ℝ := if 0 ∈ S then 2 else 1
def starTripleCost (S : Rows 4) : ℝ := if 0 ∈ S then 3 else 2

def binaryStarCost (minority : Rows 4) : ℝ :=
  (min minority.card (4 - minority.card) : ℕ)

noncomputable def mismatchCut (weight : Rows 4 → ℝ) (minority : Rows 4) : ℝ :=
  (subjectPairs 4).sum fun pair =>
    if (pair ∩ minority).card = 1 then weight pair else 0

end TreeCapacity
