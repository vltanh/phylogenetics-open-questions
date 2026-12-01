import OpenBookHulls.Finite

namespace OpenBookHullsChallenge
open OpenBookHulls
variable {d k m : ℕ} (D : Sample d k m)

theorem hull_formula (i : Fin k) :
    geodesicHull D i = cell D i := OpenBookHulls.hull_formula D i

theorem spine_formula (i : Fin k) :
    {p ∈ geodesicHull D i | p.2 = 0} =
      convexHull ℝ (spineSeeds D : Set (Point d)) := OpenBookHulls.spine_formula D i

theorem finite_termination (i : Fin k) (p : Point d) :
    p ∈ geodesicHull D i ↔ Reach D (1 + m + m * m) i p := OpenBookHulls.finite_termination D i p

theorem dimension_termination (i : Fin k) (p : Point d) :
    p ∈ geodesicHull D i ↔ Reach D (d + 3) i p := OpenBookHulls.dimension_termination D i p

theorem generator_card_bound (i : Fin k) :
    (generators D i).card ≤ m + m * m := OpenBookHulls.generator_card_bound D i

theorem hull_membership_lp (i : Fin k) (p : Point d) :
    p ∈ geodesicHull D i ↔ ∃ w : Point d → ℝ,
      (∀ z ∈ generators D i, 0 ≤ w z) ∧
      (∑ z ∈ generators D i, w z) = 1 ∧
      (∑ z ∈ generators D i, w z • z) = p := OpenBookHulls.hull_membership_lp D i p

theorem embedded_hull_compact  :
    IsCompact (embeddedHull D) := OpenBookHulls.embedded_hull_compact D

theorem embedded_hull_closed  :
    IsClosed (embeddedHull D) := OpenBookHulls.embedded_hull_closed D

end OpenBookHullsChallenge
