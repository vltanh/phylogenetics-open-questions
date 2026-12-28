module

public import BlobAmplification.Defs

@[expose] public section

namespace BlobAmplification

variable {α : Type*} [DecidableEq α]

/-- A rule layer contains all conclusions obtained from the specified input family. -/
def Produces (U : Finset α) (T : Table α) (B D : Finset (Finset α)) : Prop :=
  ∀ (S : Finset α), S ⊆ U → S.card = 5 →
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      S.erase a ∈ B → S.erase b ∈ B →
      (∃ c ∈ S, c ≠ a ∧ c ≠ b ∧
        (S.erase c ∈ B ∨ ({a, b} : Finset α) ∉ T (S.erase c))) →
      ∀ q ∈ quartets S, q ∈ D

end BlobAmplification
