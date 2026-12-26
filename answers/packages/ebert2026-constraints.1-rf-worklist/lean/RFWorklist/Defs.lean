module

public import Mathlib

@[expose] public section

namespace RFWorklist

/-- General cross-consistency of the original closure rules. -/
def CrossConsistent {Leaf Pair : Type*} (pair : Leaf → Leaf → Pair)
    (active : Pair → Prop) (s : Pair → Pair → Prop) : Prop :=
  ∀ a b c d q, active (pair a b) → s (pair a c) q →
    s (pair b d) q → s (pair a b) q

/-- Cross-consistency with singleton premises only. -/
def SingletonCross {Leaf Pair : Type*} (pair : Leaf → Leaf → Pair)
    (active : Pair → Prop) (s : Pair → Pair → Prop) : Prop :=
  ∀ a b q, active (pair a b) → s (pair a a) q →
    s (pair b b) q → s (pair a b) q

/-- A relation is sound for a valuation if truth of a destination implies truth of a source. -/
def ImplicationSound {Pair : Type*} (value : Pair → Prop) (s : Pair → Pair → Prop) : Prop :=
  ∀ p q, s p q → value q → value p

end RFWorklist
