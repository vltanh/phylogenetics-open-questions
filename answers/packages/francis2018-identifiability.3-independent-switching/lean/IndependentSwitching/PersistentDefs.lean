module

public import IndependentSwitching.FamilyDefs

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace IndependentSwitching

variable {r : ℕ}

abbrev Persistent (p : Switches r) := {i : Fin r // p.val i ≠ 1/2}

abbrev Fresh (p : Switches r) := {i : Fin r // ¬ p.val i ≠ 1/2}

def sortedBits (p : Switches r) :
    (Fin r → Bool) ≃ (Persistent p → Bool) × (Fresh p → Bool) :=
  Equiv.piEquivPiSubtypeProd (fun i => p.val i ≠ 1/2) (fun _ => Bool)

def joinBits (p : Switches r) (x : Persistent p → Bool) (y : Fresh p → Bool) :
    Fin r → Bool := (sortedBits p).symm (x,y)

def uniformMean {I : Type*} [Fintype I] (v : I → ℝ) : ℝ :=
  uniformWeight I * ∑ i, v i

variable {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    {S : Set X} {a : A} {K : Type*}

/-- Site probabilities after conditioning on the persistent coordinates. -/
def conditioned (C : Channel S a) (μ : Mutation A) (p : Switches C.r)
    (x : Persistent p → Bool) (s : X → A) : ℝ :=
  uniformMean (fun y => (C.emission μ (joinBits p x y)).mass s)

def fidelity (μ : Mutation A) : ℝ := 1 - Fintype.card A * μ.val

def distance (C : Channel S a) (b : Fin C.r → Bool) (i : ActivePair S) : ℕ :=
  lengthProfile S C.history i (C.labels b)

def pairScore (a : A) (i : ActivePair S) (row : (X → A) → ℝ) : ℝ :=
  contrast a i.val.1 i.val.2 row

end IndependentSwitching
