module

public import BlobQueries.ConsensusDefs

@[expose] public section

noncomputable section

namespace BlobQueries.Consensus

open Finset

variable {α H : Type} [DecidableEq α]

/-- An internal vertex is represented by its descendant cluster when rooted at r. -/
def pivots (r : α) (D : Finset (Finset α)) : Finset (Finset α) :=
  D.filter fun A => r ∉ A ∧ 2 ≤ A.card

def children (D : Finset (Finset α)) (A : Finset α) : Finset (Finset α) :=
  D.filter fun i => i ⊂ A ∧ ∀ j ∈ D, i ⊆ j → j ⊂ A → j = i

def branches (Y : Finset α) (D : Finset (Finset α)) (A : Finset α) :
    Finset (Finset α) :=
  insert (Y \ A) (children D A)

end BlobQueries.Consensus
