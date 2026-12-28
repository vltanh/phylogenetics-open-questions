module

public import BlobQueries.CountedDefs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

noncomputable section

namespace BlobQueries.Consensus

open Finset

variable {α H : Type} [DecidableEq α]

/-- The two orientations of each tree edge give compatible sides. -/
structure Tree (α : Type) where
  sides : Finset (Finset α)
  leaf : ∀ a, {a} ∈ sides
  opposite : ∀ S ∈ sides, ∃ T ∈ sides, ∀ a, a ∈ T ↔ a ∉ S
  nested : ∀ {S T}, S ∈ sides → T ∈ sides → ∀ {a b : α},
    a ∈ S → a ∈ T → b ∉ S → b ∉ T → S ⊆ T ∨ T ⊆ S

/-- A split of a restriction may be witnessed by a different edge of each tree. -/
def Supports (t : Tree α) (Y A : Finset α) : Prop :=
  ∃ S ∈ t.sides, ∀ a ∈ Y, a ∈ S ↔ a ∈ A

structure Cut (F : H → Tree α) (Y A : Finset α) : Prop where
  sub : A ⊆ Y
  pos : A.Nonempty
  neg : (Y \ A).Nonempty
  evidence : ∀ h, Supports (F h) Y A

def consensus (F : H → Tree α) (Y : Finset α) : Finset (Finset α) := by
  classical
  exact Y.powerset.filter (Cut F Y)

def Quartet (F : H → Tree α) (a b c d : α) : Prop :=
  ∀ h, ∃ S ∈ (F h).sides, a ∈ S ∧ b ∈ S ∧ c ∉ S ∧ d ∉ S

/-- The response names a split if every tree displays it. -/
structure Exact (F : H → Tree α) (O : QuartetRequest α → Answer) : Prop where
  first : ∀ {a b c d}, (QuartetRequest.mk a b c d).Valid →
    (O ⟨a,b,c,d⟩ = .first ↔ Quartet F a b c d)
  second : ∀ {a b c d}, (QuartetRequest.mk a b c d).Valid →
    (O ⟨a,b,c,d⟩ = .second ↔ Quartet F a c b d)
  third : ∀ {a b c d}, (QuartetRequest.mk a b c d).Valid →
    (O ⟨a,b,c,d⟩ = .third ↔ Quartet F a d b c)

/-- Branch leaf sets at an old internal vertex. -/
structure Fan (F : H → Tree α) (Y : Finset α) (P : Finset (Finset α)) : Prop where
  size : 3 ≤ P.card
  cut : ∀ {i}, i ∈ P → Cut F Y i
  cover : ∀ {z}, z ∈ Y → ∃ i ∈ P, z ∈ i
  unique : ∀ {i j}, i ∈ P → j ∈ P → ∀ {z}, z ∈ i → z ∈ j → i = j

def enlarged (F : H → Tree α) (Y : Finset α) (x : α) (i : Finset α) : Prop :=
  Cut F (insert x Y) (insert x i)

end BlobQueries.Consensus
