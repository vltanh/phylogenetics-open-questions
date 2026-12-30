module

public import RareDiscordance.LawDefs
public import RareDiscordance.CountDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace RareDiscordance


variable {X K : Type*} [Fintype X] [Field K] {m n : ℕ}

def normalized (w : X → K) (x : X) : K := w x / ∑ z, w z

def flagMass (p : Law m) (eps : ℚ) (a : Counts m) (ls : List (Likelihood m))
    (z : Fin ls.length → Option (Fin m)) : ℚ :=
  explicitWeight p eps ls z * dirichletMoment a (countFlags z)

def atLocus (i : Fin n) : Finset (Fin n → Option (Fin m)) :=
  Finset.univ.filter fun z => z i ≠ none

def markerLikelihood (p : Law m) (eps : ℚ) (a : Counts m) (ls : List (Likelihood m))
    (i : Fin ls.length) : ℚ :=
  ∑ z : Fin ls.length → Option (Fin m), (∏ j,
    if j = i ∧ z j = none then 0 else flagFactor p eps (ls.get j) (z j)) *
      dirichletMoment a (countFlags z)

end RareDiscordance
