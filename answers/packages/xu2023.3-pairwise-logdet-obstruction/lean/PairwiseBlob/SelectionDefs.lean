module

public import PairwiseBlob.TrekDefs

@[expose] public section

noncomputable section

namespace PairwiseBlob.Network

open Finset

variable {α V : Type} [DecidableEq V] {G : DAG V} {N : Model α V}
variable {u v w x y z : V} {P Q R : Finset V} {E F U W : Arcs V}
variable {a b c d : α} {A B Y : Finset α} {l : Lengths V}

/-- A directed comparison of the support sums on a quartet. -/
def PairTest (D : Distances α) (τ : ℝ) (a b c d : α) :=
  ∀ x ∈ D a c, ∀ y ∈ D b d,
    ∃ u ∈ D a d, ∃ w ∈ D b c, |(x + y) - (u + w)| ≤ τ

/-- Rank each unanchored label by the number of labels it precedes. -/
def candidate [DecidableEq α] (Y : Finset α) (a : α) (k : ℕ)
    (R : α → α → Prop) : Finset α := by
  classical
  exact insert a ((Y.erase a).filter fun i =>
    k ≤ ((Y.erase a).filter fun j => j ≠ i ∧ R i j).card)

end PairwiseBlob.Network
