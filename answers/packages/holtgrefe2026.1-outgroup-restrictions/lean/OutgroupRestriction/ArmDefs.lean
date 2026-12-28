module

public import OutgroupRestriction.Defs

set_option autoImplicit false

@[expose] public section

namespace OutgroupRestriction

/-- The labels on an oriented side retained by a pair probe. -/
def onPair {L : Type*} [DecidableEq L] (x y : L) (l : List L) : List L :=
  l.filter fun t => decide (t = x ∨ t = y)

/-- Equality up to exchange of the incoming arms of a terminal reticulation. -/
def ArmsEq {L : Type*} (a b c d : List L) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Pair observations allow a separate exchange of the arms on each query. -/
def ArmData {L : Type*} [DecidableEq L] (a b c d : List L) : Prop :=
  ∀ x y, ArmsEq (onPair x y a) (onPair x y b) (onPair x y c) (onPair x y d)

end OutgroupRestriction
