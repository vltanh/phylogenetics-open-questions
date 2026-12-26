module
public import EPARateScalerFocus.Defs

@[expose] public section
namespace EPARateScalerFocus
open Finset

/-- Flags record query membership on oriented backbone sides.
The common singleton query side is omitted. -/
def insertion {α : Type*} [DecidableEq α] (T : Finset (Finset α)) (s : Finset α) :
    Finset (Finset α × Bool) :=
  (T ×ˢ univ).filter fun x => x.1 = s ∨ x.2 = decide (s ⊆ x.1)

/-- Common sides strictly between the attachment edges in the containment test. -/
def separating {α : Type*} [DecidableEq α] (T B : Finset (Finset α)) (s t : Finset α) :
    Finset (Finset α) :=
  T.filter fun a => a ∈ B ∧ a ≠ s ∧ a ≠ t ∧ decide (s ⊆ a) ≠ decide (t ⊆ a)

end EPARateScalerFocus
