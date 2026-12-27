module

public import PrecedenceIdeals.Defs

public section

namespace PrecedenceIdeals

theorem ideal_count_recurrence {A : Type} [Fintype A] [Preorder A] [DecidableEq A]
    [DecidableRel ((· ≤ ·) : A → A → Prop)] (s : Finset A) (x : A) (hx : x ∈ s) :
    Nat.card (Ideal s) =
      Nat.card (Ideal (s \ upper s x)) + Nat.card (Ideal (s \ lower s x)) := by
  sorry

theorem ideal_count_empty {A : Type} [Preorder A] :
    Nat.card (Ideal (∅ : Finset A)) = 1 := by
  sorry

end PrecedenceIdeals
