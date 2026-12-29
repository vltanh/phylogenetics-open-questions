module

public import SoftCluster.GreedyDefs

@[expose] public section

namespace SoftCluster

universe u

/-- A legal run records its length and the number of nonminimal contractions. -/
inductive LegalRun : {α : Type u} → [DecidableEq α] → [Fintype α] →
    Finset (Finset α) → ℕ → ℕ → Prop
  | stop {α : Type u} [DecidableEq α] [Fintype α]
      (F : Finset (Finset α)) (single : Fintype.card α = 1) :
      LegalRun F 0 0
  | minimal {α : Type u} [DecidableEq α] [Fintype α]
      (F : Finset (Finset α)) (A : Finset α) (hA : MinimalNontrivial F A)
      {k d : ℕ} (tail : LegalRun (quotientFamily A F) k d) :
      LegalRun F (k + 1) d
  | skip {α : Type u} [DecidableEq α] [Fintype α]
      (F : Finset (Finset α)) (A : Finset α) (hA : Stable F A) (size : 2 ≤ A.card)
      (nonminimal : ¬ MinimalNontrivial F A)
      {k d : ℕ} (tail : LegalRun (quotientFamily A F) k d) :
      LegalRun F (k + 1) (d + 1)

end SoftCluster
