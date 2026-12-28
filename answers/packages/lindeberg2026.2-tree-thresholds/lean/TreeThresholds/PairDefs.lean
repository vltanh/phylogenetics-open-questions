module

public import TreeThresholds.TableDefs
public import TreeThresholds.SpectrumDefs

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft
open Finset Relation
open scoped Classical

universe u

variable {X : Type u} [Fintype X] [DecidableEq X]

def PairTable (i : Input X) (μ : Profile X) : Prop :=
  univ ∈ univ.image μ ∧ ∀ s ∈ univ.image μ, ∃ B : Finset (Finset X),
    B ⊆ univ.image μ ∧ B.card ≤ 2 ∧ (∀ t ∈ B, t ⊂ s) ∧ Fits i μ s B

def BinaryAt (i : Input X) (μ : Profile X) (m : ℕ) : Prop :=
  ∃ (V : Type u) (_ : Fintype V) (G : Diagram X V), Fintype.card V = m ∧
    G.Binary ∧ ∃ C l, G.Local i μ C l

def BinaryBounded (i : Input X) (m : ℕ) : Prop :=
  ∃ (V : Type u) (_ : Fintype V) (G : Diagram X V), Fintype.card V ≤ m ∧ G.Binary ∧ G.Realizes i

end TreeThresholdsDraft
