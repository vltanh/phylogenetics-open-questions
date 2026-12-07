module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace ConditionalMediansDraft

def symmCount {C : Type*} [DecidableEq C] (a b : Finset C) : ℕ :=
  (a \ b).card + (b \ a).card

noncomputable def support {I C : Type*} [Fintype I] [DecidableEq C]
    (weights : I → ℚ) (profile : I → Finset C) (component : C) : ℚ :=
  ∑ i, if component ∈ profile i then weights i else 0

noncomputable def distanceLoss {I C : Type*} [Fintype I] [DecidableEq C]
    (weights : I → ℚ) (profile : I → Finset C) (candidate : Finset C) : ℚ :=
  ∑ i, weights i * (symmCount candidate (profile i) : ℚ)

def featureLoss (weight support : ℚ) (selected : Bool) : ℚ :=
  if selected then weight - support else support

def jaccard {C : Type*} [DecidableEq C] (a b : Finset C) : ℚ :=
  if (a ∪ b).card = 0 then 0 else (symmCount a b : ℚ) / (a ∪ b).card

def circle00 : Finset (Fin 4) := {0, 2}
def circle01 : Finset (Fin 4) := {0, 3}
def circle10 : Finset (Fin 4) := {1, 2}

def threeOrderLoss (candidate : Finset (Fin 4)) : ℚ :=
  jaccard candidate circle00 + 3 * jaccard candidate circle01 +
    3 * jaccard candidate circle10

noncomputable def rootScore {B V : Type*} [Fintype B] (base : ℚ)
    (g : B → ℚ) (side : B → V → Bool) (leaf : V) : ℚ :=
  base - ∑ b, if side b leaf then g b else 0

end ConditionalMediansDraft
