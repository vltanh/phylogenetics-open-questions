module

public import MultiParent.Defs

@[expose] public section
namespace MultiParent

noncomputable section

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {C : Finset I}

/-- The star family with nonnegative normal lengths and positive inheritance. -/
structure NonnegativeStar (P : Parameters I C) : Prop where
  trunk : 0 ≤ P.trunk
  child : 0 ≤ P.child
  arm : ∀ i, 0 ≤ P.arm i
  anchor : ∀ i, 0 ≤ P.anchor i
  witness : ∀ i, 0 ≤ P.witness i
  pos : ∀ i, 0 < P.prob i
  sum : ∑ i, P.prob i = 1

/-- A witness fixes the probability only on an arm of positive length. -/
def Free (P : Parameters I C) (i : I) : Prop := i ∉ C ∨ P.arm i = 0

/-- Probability can decrease at a free coordinate unless its positive arm
already occupies its entire rootward length below the branching vertex. -/
def Slack (P : Parameters I C) (i : I) : Prop := P.arm i = 0 ∨ 0 < P.anchor i

def Rigid (P : Parameters I C) : Prop :=
  ∀ i j, Free P i → Free P j → Slack P j → i = j

structure BoundaryFiber (P : Parameters I C) (q : I → ℝ) : Prop where
  pos : ∀ i, 0 < q i
  sum : ∑ i, q i = 1
  fixed : ∀ i, ¬ Free P i → q i = P.prob i
  bound : ∀ i, mass P i ≤ q i * total P i

def BoundaryIdentifiable (P : Parameters I C) : Prop :=
  ∀ Q, NonnegativeStar Q → SameDistances P Q → P = Q

end

end MultiParent
