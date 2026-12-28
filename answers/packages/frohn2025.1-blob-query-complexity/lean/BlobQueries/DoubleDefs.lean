module

public import BlobQueries.GraphDefs
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

noncomputable section

namespace BlobQueries.Network

open Finset

variable {V : Type}

/-- Travel up on the left, switch at a common ancestor, travel down on the right. -/
def turn (G : DAG V) : Sum V V → Sum V V → Prop
  | .inl v, .inl w => G.edge w v
  | .inl v, .inr w => v = w
  | .inr v, .inr w => G.edge v w
  | .inr _, .inl _ => False

variable [Fintype V]

def height (G : DAG V) := univ.sup G.rank

def numbering (G : DAG V) : Sum V V → ℕ
  | .inl v => height G - G.rank v
  | .inr v => height G + 1 + G.rank v

def double (G : DAG V) : DAG (Sum V V) where
  edge := turn G
  rank := numbering G
  rises {u v} e := by
    have hb (x) : G.rank x ≤ height G := le_sup (f := G.rank) (mem_univ x)
    cases u with
    | inl a =>
      cases v with
      | inl b =>
        have h := G.rises (show G.edge b a from e)
        have := hb a
        simp only [numbering]
        omega
      | inr => simp only [numbering]; omega
    | inr a =>
      cases v with
      | inl => exact False.elim e
      | inr b =>
        have h := G.rises (show G.edge a b from e)
        simp only [numbering]
        omega

variable {α : Type} [DecidableEq V]

def leftTaxa (N : Model α V) (A : Finset α) (x : Sum V V) :=
  ∃ a ∈ A, x = Sum.inl (N.taxon a)

def rightTaxa (N : Model α V) (B : Finset α) (x : Sum V V) :=
  ∃ b ∈ B, x = Sum.inr (N.taxon b)

def Controls (N : Model α V) (A B : Finset α) (v : V) :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ ⦃t P Q⦄, Walk N.toDAG t (N.taxon a) P →
    Walk N.toDAG t (N.taxon b) Q → v ∈ P

def Separated (N : Model α V) (A B : Finset α) :=
  ∀ σ : Switch N, ∃ t, ∀ a ∈ A, ∀ b ∈ B,
    ¬(Reaches σ.graph t (N.taxon a) ↔ Reaches σ.graph t (N.taxon b))

end BlobQueries.Network
