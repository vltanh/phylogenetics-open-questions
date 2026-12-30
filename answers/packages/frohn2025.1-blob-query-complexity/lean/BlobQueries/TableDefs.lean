module

public import BlobQueries.ConsensusDefs

@[expose] public section

noncomputable section

namespace BlobQueries.Consensus

open Finset

variable {α H : Type} [DecidableEq α]

/-- Contributions to twice the unweighted path distance, since both
orientations of a cut are stored. -/
def crosses (S : Finset α) (a b : α) : ℕ := if a ∈ S ↔ b ∈ S then 0 else 1

def distance (D : Finset (Finset α)) (a b : α) := ∑ S ∈ D, crosses S a b

def pairs (D : Finset (Finset α)) (a b c d : α) : Prop :=
  ∃ S ∈ D, a ∈ S ∧ b ∈ S ∧ c ∉ S ∧ d ∉ S

/-- A B-quartet is unresolved in the global tree restricted to the four taxa. -/
def BlobQuartet (D : Finset (Finset α)) (a b c d : α) : Prop :=
  ¬pairs D a b c d ∧ ¬pairs D a c b d ∧ ¬pairs D a d b c

def entry (d : α → α → ℕ) (a b c z : α) : Bool :=
  decide (d a b + d c z = d a c + d b z ∧ d a b + d c z = d a z + d b c)

end BlobQueries.Consensus
