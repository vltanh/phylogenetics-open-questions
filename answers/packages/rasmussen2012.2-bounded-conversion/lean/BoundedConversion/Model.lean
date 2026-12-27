module

public import Mathlib

@[expose] public section

open scoped BigOperators Matrix
open Matrix

namespace BoundedConversion

variable {D : Type*} [Fintype D] [DecidableEq D]
variable {E : Type*} [Fintype E] [DecidableEq E]

def occupancy (a : D → ℕ) : ℕ := ∑ d, a d

def admissible (a : D → ℕ) (capacity : D → Option ℕ) : Prop :=
  ∀ d k, capacity d = some k → a d ≤ k

noncomputable def merge (dest : D → E) (a : D → ℕ) (e : E) : ℕ :=
  ∑ d, if dest d = e then a d else 0

def coalescenceRate (a : D → ℕ) (rate : D → ℝ) (d : D) : ℝ :=
  ((a d).choose 2 : ℝ) * rate d

def migrationRate (a : D → ℕ) (rate : D → D → ℝ) (d e : D) : ℝ :=
  (a d : ℝ) * rate d e

abbrev CountState (D : Type*) [Fintype D] (k : ℕ) :=
  {a : D → Fin (k+1) // ∑ i, (a i).val ≤ k}

variable {I : Type*} [Fintype I] [DecidableEq I]

def stochastic (P : Matrix I I ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ i, ∑ j, P i j = 1

noncomputable def continuation (P : Matrix I I ℝ) (g : I → ℝ) (i : I) : ℝ :=
  ∑ j, P i j * g j

noncomputable def conditionalStep (P : Matrix I I ℝ) (g : I → ℝ)
    (i j : I) : ℝ :=
  P i j * g j / continuation P g i

noncomputable def poissonWeight (z : ℝ) (j : ℕ) : ℝ :=
  z ^ j / (j.factorial : ℝ)

noncomputable def mass (z : ℝ) (J : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (J+1), poissonWeight z j

noncomputable def scalarTailBound (z : ℝ) (J : ℕ) : ℝ :=
  poissonWeight z (J+1) / (1 - z / ((J+2 : ℕ) : ℝ))

noncomputable def truncatedAction (P : Matrix I I ℝ) (g : I → ℝ)
    (z : ℝ) (J : ℕ) (i : I) : ℝ :=
  ∑ j ∈ Finset.range (J+1), poissonWeight z j * (((P ^ j) *ᵥ g) i)

noncomputable def totalAction (P : Matrix I I ℝ) (g : I → ℝ)
    (z : ℝ) (i : I) : ℝ :=
  Real.exp (-z) * ∑' j : ℕ, poissonWeight z j * (((P ^ j) *ᵥ g) i)

noncomputable def finiteMass (w : I → ℝ) (S : Finset I) : ℝ :=
  ∑ i ∈ S, w i

noncomputable def finiteCondition (w : I → ℝ) (S : Finset I) (i : I) : ℝ :=
  if i ∈ S then w i / finiteMass w S else 0

noncomputable def totalVariation (p q : I → ℝ) : ℝ :=
  (∑ i, |p i - q i|) / 2

end BoundedConversion
