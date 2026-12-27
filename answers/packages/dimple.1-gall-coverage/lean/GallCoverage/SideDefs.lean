module

public import GallCoverage.OrbitDefs

set_option autoImplicit false

@[expose] public section

namespace GallCoverageDraft

open Finset

variable {X S : Type*}

structure SideWords (M : Finset X) (S : Type*) where
  position : X → S
  word : S → List X
  simple : ∀ i, (word i).Nodup
  incidence : ∀ x i, x ∈ word i ↔ x ∈ M ∧ position x = i

/-- In the symmetric terminal case the root arms identify corresponding sides. -/
def wingTest (G : Type*) [Group G] [MulAction G S] (M : Finset X)
    (f t : X → S) : Prop :=
  ∃ wing : S → Bool,
    (∀ g : G, ∀ x ∈ M, ∀ y ∈ M,
      (wing (g • f x) = wing (g • f y) ↔ wing (f x) = wing (f y))) ∧
    (∀ x ∈ M, ∀ g h : G, wing (g • f x) = wing (h • f x) → g • f x = h • f x) ∧
    (∀ x ∈ M, ∀ y ∈ M, (wing (f x) = wing (f y) ↔ wing (t x) = wing (t y)))

end GallCoverageDraft
