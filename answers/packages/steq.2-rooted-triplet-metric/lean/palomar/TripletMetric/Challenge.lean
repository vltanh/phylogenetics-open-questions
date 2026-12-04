import TripletMetric.Defs

open TripletMetric

namespace TripletMetricChallenge

theorem opposite_anchors_recover_depth {X : Type} [DecidableEq X]
    (M : CoalescentDepths X) {a b x y : X} (hab : a ≠ b)
    (hopposite : M.height a b = 0) (hxy : x ≠ y) :
    twoAnchorDistance M.support a b x y = Real.exp (-M.height x y) := by
  sorry

theorem anchor_comparison_orders_depth {X : Type} (M : CoalescentDepths X)
    {a x y : X} (hax : a ≠ x) (hay : a ≠ y) (hxy : x ≠ y) :
    M.support a x y > M.support a y x ↔ M.height a x > M.height a y := by
  sorry

theorem anchored_distance_ultrametric {X : Type} [DecidableEq X]
    (M : CoalescentDepths X) {a b : X} (hab : a ≠ b) (hopposite : M.height a b = 0)
    (x y z : X) :
    twoAnchorDistance M.support a b x y ≤
      max (twoAnchorDistance M.support a b x z) (twoAnchorDistance M.support a b y z) := by
  sorry

theorem frequency_perturbation_bound {X : Type} [DecidableEq X]
    (p q : X → X → X → ℝ) (a b x y : X) {ε : ℝ} (hε : 0 ≤ ε)
    (close : ∀ u v w, u ≠ v → u ≠ w → v ≠ w → |p u v w - q u v w| ≤ ε) :
    |twoAnchorDistance p a b x y - twoAnchorDistance q a b x y| ≤ (3 / 2 : ℝ) * ε := by
  sorry

end TripletMetricChallenge
