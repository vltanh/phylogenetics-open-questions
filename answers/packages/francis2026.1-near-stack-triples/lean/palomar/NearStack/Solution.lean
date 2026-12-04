module

public import NearStack.Defs

set_option autoImplicit false

@[expose] public section

namespace NearStackChallenge

open NearStack

/-- Proposition 1. Two triple conditions recover the visibility set once the pair is known. -/
theorem weak_candidate_unique (N : Network) (hN : N.Normal) (a b g : ℤ)
    (h : N.OtherParent a b g) (W : Finset ℤ) :
    WeakCandidate N a b W ↔ W = N.visible g := by
  sorry

/-- The local combinatorial uniqueness used for the second attachment edge. -/
theorem eligible_head_unique (N : Network) (hN : N.Normal) (v w : ℤ)
    (hv : N.inDegree v = 1) (hw : N.inDegree w = 1)
    (hvchild : ¬ N.ReticChild v) (hwchild : ¬ N.ReticChild w)
    (hvisible : N.visible v = N.visible w) (hnonempty : (N.visible v).Nonempty) :
    v = w := by
  sorry

/-- A minimal counterexample pair shares no ordinary or oriented reticulated cherry. -/
theorem minimal_collision_has_no_shared_cherry (N M : Network) (h : Collision N M)
    (least : ∀ D E : Network, Collision D E → N.leaves.card ≤ D.leaves.card) :
    (∀ a b, ¬ N.Cherry a b ∧ ¬ M.Cherry a b) ∧
      (∀ a b, ¬ (N.ReticCherry a b ∧ M.ReticCherry a b)) := by
  sorry

/-- The five-condition test has a false positive on five leaves. -/
theorem witness_five_false_positive :
    witnessFive.Normal ∧ witnessFive.NoNearSiblings ∧ witnessFive.leaves.card = 5 ∧
      FullCandidate witnessFive 1 2 {4} ∧
      (∀ x ∈ witnessFive.leaves \ {1, 2}, witnessFive.HasTriple 1 2 x) ∧
      ¬ witnessFive.ReticCherry 1 2 := by
  sorry

/-- The seven-leaf witness has no ordinary cherry and the test misses both genuine pairs. -/
theorem witness_seven_misses_cherries :
    witnessSeven.Normal ∧ witnessSeven.NoNearSiblings ∧ witnessSeven.leaves.card = 7 ∧
      (∀ a b, ¬ witnessSeven.Cherry a b) ∧
      (∀ a b, witnessSeven.ReticCherry a b ↔ (a = 4 ∨ a = 5) ∧ b = 6) ∧
      (∀ a b, witnessSeven.ReticCherry a b → ∀ W, ¬ FullCandidate witnessSeven a b W) := by
  sorry

/-- The finite bound checked by the executable network census. -/
theorem no_small_collision (N M : Network) (hsize : N.leaves.card ≤ 10) :
    ¬ Collision N M := by
  sorry

end NearStackChallenge
