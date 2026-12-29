module

public import BlobAmplification.Defs

@[expose] public section

namespace BlobAmplification

variable {α : Type*} [DecidableEq α]

open Finset

abbrev trigger (T : Table α) (B : Finset (Finset α)) (F : Finset α) : Prop :=
  ∃ a ∈ F, ∃ b ∈ F, a ≠ b ∧ F.erase a ∈ B ∧ F.erase b ∈ B ∧
    ∃ c ∈ F, c ≠ a ∧ c ≠ b ∧ (F.erase c ∈ B ∨ ({a,b} : Finset α) ∉ T (F.erase c))

def round (U : Finset α) (T : Table α) (B : Finset (Finset α)) : Finset (Finset α) :=
  B ∪ ((U.powersetCard 5).filter (trigger T B)).biUnion quartets

abbrev adjacent (B : Finset (Finset α)) (P : Finset α) (a b : α) : Prop :=
  a ∉ P ∧ b ∉ P ∧ a ≠ b ∧ ({a,b} ∪ P) ∈ B

def pairEntry (B : Finset (Finset α)) (P : Finset α) (a b : α) : ℕ :=
  if adjacent B P a b then 1 else 0

abbrev squareEntry (U : Finset α) (B : Finset (Finset α)) (P : Finset α) (a b : α) : Prop :=
  ∃ z ∈ U, adjacent B P a z ∧ adjacent B P b z

def square (U : Finset α) (T : Table α) (B : Finset (Finset α)) :=
  B ∪ (quartets U).filter fun q =>
    ∃ a ∈ q, ∃ b ∈ q, a ≠ b ∧ ({a,b} : Finset α) ∉ T q ∧
      squareEntry U B ((q.erase a).erase b) a b

end BlobAmplification
