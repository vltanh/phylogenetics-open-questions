module

public import BlobAmplification.Defs

@[expose] public section

namespace BlobAmplification

variable {α : Type*} [DecidableEq α]

/-- Restricting to a row, a taxon has at most one partner. -/
def Matching (U : Finset α) (T : Table α) : Prop :=
  ∀ q ∈ quartets U, ∀ y ∈ q, ∀ b ∈ q, ∀ d ∈ q, b ≠ d →
    ({y,b} : Finset α) ∈ T q → ({y,d} : Finset α) ∉ T q

/-- Winner of the comparisons in an ordered list, starting at c. -/
def champion (T : Table α) (y a c : α) : List α → α
  | [] => c
  | b::l => champion T y a (if ({y,b} : Finset α) ∈ T {a,y,c,b} then b else c) l

/-- Candidate containing the anchor pair and a vertex that reaches all rivals. -/
def seedRow (T : Table α) (y a c d : α) (old : List α) : Finset α :=
  let u := champion T y a c (d :: old)
  {y,a,c,if u = c then d else u}

/-- Add one seed per remaining taxon, keeping the indicated anchors. -/
def basis (T : Table α) (a c d : α) (old : List α) : List α → Finset (Finset α)
  | [] => ∅
  | y :: ys => insert (seedRow T y a c d old) (basis T a c d (y :: old) ys)

def baseSet (a c d : α) (old : List α) : Finset α := {a,c,d} ∪ old.toFinset

end BlobAmplification
