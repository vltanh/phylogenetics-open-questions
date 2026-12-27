module

public import GallCoverage.IdealDefs
public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

@[expose] public section

namespace GallCoverageDraft

open Finset

variable {X S : Type*}

def aligns {G : Type*} [Group G] [MulAction G S]
    (left right : X → S) (A : Finset X) (g : G) : Prop :=
  ∀ x ∈ A, g • left x = right x

noncomputable def alignments (G : Type*) [Group G] [Fintype G] [MulAction G S]
    (left right : X → S) (A : Finset X) : Finset G := by
  classical exact univ.filter (aligns left right A)

/-- A rooted graph with local binary choices for a faithful action.
A flag at a split is the choice between its ordered child slots. -/
structure BinaryAction (G V : Type*) where
  root : V
  edge : V → V → Prop
  rank : V → ℕ
  parent : ∀ v, v = root ∨ ∃ u, edge u v
  rises : ∀ u v, edge u v → rank u < rank v
  image : G → V → V
  fixes : ∀ g, image g root = root
  faithful : ∀ g h, (∀ v, image g v = image h v) → g = h
  folds : Finset V
  flag : G → V → Bool
  step : ∀ g h u v, edge u v → image g u = image h u →
    (u ∈ folds → flag g u = flag h u) → image g v = image h v
  read : ∀ g h u v, edge u v → u ∈ folds → image g u = image h u →
    image g v = image h v → flag g u = flag h u

def forced {G V : Type*} (D : BinaryAction G V) : Prop :=
  ∃ p q v, p ≠ q ∧ D.rank p = D.rank q ∧ D.edge p v ∧ D.edge q v ∧ p ∈ D.folds

end GallCoverageDraft
