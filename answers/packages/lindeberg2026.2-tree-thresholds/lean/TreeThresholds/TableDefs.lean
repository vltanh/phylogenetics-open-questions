module

public import TreeThresholds.BinaryDefs

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft
open Finset Relation

universe u

variable {X : Type u} [DecidableEq X]

def Limited (i : Input X) (k : ℕ) : Prop :=
  ∃ (V : Type u) (_ : Finite V) (G : Diagram X V),
    G.Rooted ∧ G.DegreeBound k ∧ G.Realizes i

def CoverTable [Fintype X] (i : Input X) (μ : Profile X) (k : ℕ) : Prop :=
  ∃ S : Finset (Finset X), univ ∈ S ∧ ∀ s ∈ S,
    s.Nonempty ∧ ClosedAt i μ s ∧ ∃ B : Finset (Finset X),
      B ⊆ S ∧ B.card ≤ k ∧ (∀ t ∈ B, t ⊂ s) ∧ Fits i μ s B

end TreeThresholdsDraft
