module

public import RootedEdgeSupport.GraphModel

@[expose] public section

noncomputable section

namespace RootedEdgeSupport

universe u v w


namespace Net

open Finset

variable {A : Type u}


def pendant (x : A) (u : ℕ) : Token A := (.inl s(.inl x,.inr u),0)

def stemEdge (A : Type u) (u v : ℕ) : Token A := (.inl s(.inr u,.inr v),0)

def absent (G : Graph A) (x : A) : Prop := ∀ t ∈ G, (.inl x : Node A) ∉ endpoints t.1

variable [DecidableEq A]

def frame (G : Graph A) (c : A) (u v : ℕ) : Graph A :=
  G ∪ {stemEdge A u v,pendant c v}

def triple (G : Graph A) (a b c : A) (u v : ℕ) : Graph A :=
  frame G c u v ∪ {pendant a u,pendant b v}

end Net

end RootedEdgeSupport
