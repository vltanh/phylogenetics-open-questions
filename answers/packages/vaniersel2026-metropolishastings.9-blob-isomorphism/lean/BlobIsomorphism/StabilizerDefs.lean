module

public import BlobIsomorphism.EncodeDefs

set_option autoImplicit false

@[expose] public section

namespace BlobIsomorphism

variable {V C : Type}

/-- Automorphisms fixing all vertices outside `U`. -/
abbrev Stabilizer (G : Table V C) (U : Set V) :=
  {e : Iso G G // ∀ x ∉ U, e.val x = x}

/-- The undiscovered neighbours of a known vertex. -/
def fresh (G : Table V C) (U : Set V) (x : V) : Set V := {y | y ∈ U ∧ Adj G x y}

/-- Possible images of a chosen vertex under the current pointwise stabilizer. -/
def orbit (G : Table V C) (U : Set V) (u : V) : Set V :=
  {v | ∃ e : Stabilizer G U, e.val.val u = v}

def unmarked (G : Table V C) (p : C → Prop) : Set V := {x | ¬ p (G.label x)}

/-- A locked seed of support degree at most two. -/
def Seed (G : Table V C) (p : C → Prop) : Prop :=
  ∃ x, p (G.label x) ∧ Nat.card (Neighbour G x) ≤ 2

end BlobIsomorphism
