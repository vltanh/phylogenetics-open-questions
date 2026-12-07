module

public import RFWorklist.Defs

public section

set_option warningAsError false

open RFWorklist

namespace RFWorklistChallenge

/-- The singleton-preloaded propagation rule gives exactly the source cross rule. -/
theorem singleton_cross_equivalence {Leaf Pair : Type*} (pair : Leaf → Leaf → Pair)
    (active : Pair → Prop) (s : Pair → Pair → Prop)
    (trans : ∀ p q r, s p q → s q r → s p r)
    (preload : ∀ a b, active (pair a b) → s (pair a a) (pair a b))
    (closedSupport : ∀ p q, s p q → active p) :
    CrossConsistent pair active s ↔ SingletonCross pair active s := by
  sorry

/-- Original cross-consistency gives both the singleton rule and the preload. -/
theorem cross_rules_with_preload {Leaf Pair : Type*} (pair : Leaf → Leaf → Pair)
    (active : Pair → Prop) (s : Pair → Pair → Prop)
    (singletonActive : ∀ a, active (pair a a))
    (reflexive : ∀ p, active p → s p p)
    (trans : ∀ p q r, s p q → s q r → s p r)
    (closedSupport : ∀ p q, s p q → active p) :
    CrossConsistent pair active s ↔
      SingletonCross pair active s ∧
      (∀ a b, active (pair a b) → s (pair a a) (pair a b)) := by
  sorry

/-- Under conjunction of endpoint values, the inferred cross comparison
is valid in the Boolean implication relation used for circuit soundness. -/
theorem cross_preserves_valuation {Leaf Pair : Type*} (pair : Leaf → Leaf → Pair)
    (leafValue : Leaf → Prop) (pairValue : Pair → Prop)
    (endpoint : ∀ a b, pairValue (pair a b) ↔ leafValue a ∧ leafValue b)
    (s : Pair → Pair → Prop) (sound : ImplicationSound pairValue s)
    (a b c d : Leaf) (q : Pair) (first : s (pair a c) q) (second : s (pair b d) q) :
    pairValue q → pairValue (pair a b) := by
  sorry

/-- With the query present, forbidding its strict order forces a reverse
fact into a leaf singleton. The irreversibility of that fact is (Y1). -/
theorem forbidden_singleton_conflict {Pair : Type*} (s f : Pair → Pair → Prop)
    (sourceSingleton targetPair : Pair) (different : targetPair ≠ sourceSingleton)
    (conditionalSymmetry : ∀ p q, f p q → s p q → s q p)
    (singletonMinimal : ∀ p, s p sourceSingleton → p = sourceSingleton)
    (forbiddenQuery : f sourceSingleton targetPair) :
    ¬ s sourceSingleton targetPair := by
  sorry

end RFWorklistChallenge
