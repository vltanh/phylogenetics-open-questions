module

public import TreeThresholds.DiagramDefs

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft
open Finset Relation

variable {X V : Type*} [DecidableEq X]

def Diagram.DegreeBound (G : Diagram X V) (k : ℕ) : Prop :=
  ∀ u, ∃ B : Finset V, B.card ≤ k ∧ ∀ v, G.edge u v ↔ v ∈ B

def Diagram.NoUnary (G : Diagram X V) : Prop :=
  ∀ u v, G.edge u v → ∃ w, G.edge u w ∧ w ≠ v

def Fits (i : Input X) (μ : Profile X) (s : Finset X) (B : Finset (Finset X)) : Prop :=
  ∀ p, Support i p → p.val ⊆ s → μ p ≠ s → ∃ t ∈ B, p.val ⊆ t

inductive Good (i : Input X) (μ : Profile X) (k : ℕ) : Finset X → Prop
  | grow (s : Finset X) (B : Finset (Finset X)) (nonempty : s.Nonempty)
      (closed : ClosedAt i μ s) (cap : B.card ≤ k)
      (smaller : ∀ t ∈ B, t ⊂ s) (cover : Fits i μ s B)
      (sub : ∀ t ∈ B, Good i μ k t) : Good i μ k s

def BoundedRealization [Fintype X] (i : Input X) (k : ℕ) : Prop :=
  ∃ S : Set (Finset X), ∃ G : Diagram X S,
    G.Rooted ∧ G.NoUnary ∧ G.DegreeBound k ∧ G.Realizes i

end TreeThresholdsDraft
