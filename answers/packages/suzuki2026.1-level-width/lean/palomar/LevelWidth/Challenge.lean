import LevelWidth.Defs

open LevelWidth

namespace LevelWidthChallenge

/-- The count cap commutes with joining two nonnegative counts. -/
theorem cap_join (k a b : ℕ) : cap k (cap k a + cap k b) = cap k (a + b) := by
  sorry

/-- The cap commutes with the choice of a larger reachable count. -/
theorem cap_choice (k a b : ℕ) : max (cap k a) (cap k b) = cap k (max a b) := by
  sorry

/-- One round-up after a join multiplies the previous common factor by at most
the bucket ratio, without requiring twice the child height. -/
theorem rounded_join_bound (x y x' y' factor bucket : ℝ) (xn : 0 ≤ x) (yn : 0 ≤ y)
    (largeFactor : 1 ≤ factor) (largeBucket : 1 ≤ bucket)
    (xBound : x ≤ x' ∧ x' ≤ factor * x)
    (yBound : y ≤ y' ∧ y' ≤ factor * y)
    (rounded : ℝ) (roundedBound : x' + y' ≤ rounded ∧ rounded ≤ bucket * (x' + y')) :
    x + y ≤ rounded ∧ rounded ≤ (bucket * factor) * (x + y) := by
  sorry

/-- The degree requirements force a route between the original ends. -/
theorem gadget_forces_route {V : Type*} (kept : V → V → Prop) (u p q r v : V)
    (enter : Arc kept u p) (mid : Arc kept p q) (exit : Arc kept r v)
    (hasParent : Arc kept p r ∨ Arc kept q r) :
    GadgetRoute kept u p q r v := by
  sorry

end LevelWidthChallenge
