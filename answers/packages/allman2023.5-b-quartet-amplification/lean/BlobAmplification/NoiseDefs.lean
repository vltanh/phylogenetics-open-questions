module

public import BlobAmplification.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace BlobAmplification

variable {α : Type*} [DecidableEq α]

open Finset
noncomputable section

/-- Any two labels left in a side of size two must form a cherry. -/
def SplitTable (L R : Finset α) (T : Table α) : Prop :=
  ∀ q ∈ quartets (L ∪ R), ∀ X ∈ ({L,R} : Finset (Finset α)),
    (q ∩ X).card = 2 → q ∩ X ∈ T q

def resolved (L R : Finset α) := quartets (L ∪ R) \ polytomySeeds L R

def errorMass (E : Finset (Finset α)) (p : Finset α → ℝ) (S : Finset (Finset α)) : ℝ :=
  (∏ q ∈ S, p q) * ∏ q ∈ E \ S, (1 - p q)

def collapseMass (L R : Finset α) (T : Table α) (p : Finset α → ℝ) : ℝ := by
  classical
  exact ∑ S ∈ (resolved L R).powerset,
    if closure (L ∪ R) T (polytomySeeds L R ∪ S) = quartets (L ∪ R)
    then errorMass (resolved L R) p S else 0

end

end BlobAmplification
