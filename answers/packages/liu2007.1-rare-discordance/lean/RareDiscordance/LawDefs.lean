module

public import RareDiscordance.ModelDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace RareDiscordance


variable {X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def ProbabilityVector (p : X → K) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def blend (e : K) (p h : X → K) : X → K :=
  fun g => (1 - e) * p g + e * h g

def Compatible (e : K) (p r : X → K) : Prop :=
  ∃ h : X → K, ProbabilityVector h ∧ r = blend e p h

def distance (p q : X → K) : K :=
  (∑ x, |p x - q x|) / 2

def positiveSide (p q : X → K) : Finset X :=
  Finset.univ.filter fun g => q g < p g

def mass (p : X → K) (A : Finset X) : K := ∑ g ∈ A, p g

def triple (i : Fin 3) (u : K) : Fin 3 → K :=
  fun j => if j = i then 1 - 2 * u / 3 else u / 3

def marginal {Y : Type*} [DecidableEq Y] (u : X → Y) (p : X → K) (y : Y) : K :=
  ∑ x, if u x = y then p x else 0

def meanScore (p : X → K) (f : X → K) : K := ∑ x, p x * f x

def channel {Y : Type*} (M : X → Y → K) (p : X → K) : Y → K :=
  fun y => ∑ x, p x * M x y

end RareDiscordance
