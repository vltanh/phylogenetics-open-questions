module

public import TripletMetric.Defs

set_option warningAsError false

public noncomputable section

namespace TripletMetric

variable {X : Type}

theorem opposite_anchors_recover_depth [DecidableEq X] (M : CoalescentDepths X)
    {a b x y : X} (_hab : a ≠ b) (hopposite : M.height a b = 0) (hxy : x ≠ y) :
    twoAnchorDistance M.support a b x y = Real.exp (-M.height x y) := by
  sorry

theorem all_witnesses_bounded_by_anchors [DecidableEq X] (M : CoalescentDepths X)
    {a b x y : X} (hopposite : M.height a b = 0) (hxy : x ≠ y) (z : X) :
    witness M.support x y z ≤
      max (1 / 3 : ℝ) (max (witness M.support x y a) (witness M.support x y b)) := by
  sorry

theorem anchor_comparison_orders_depth (M : CoalescentDepths X)
    {a x y : X} (hax : a ≠ x) (hay : a ≠ y) (hxy : x ≠ y) :
    M.support a x y > M.support a y x ↔ M.height a x > M.height a y := by
  sorry

theorem tournament_finds_opposite_root (M : CoalescentDepths X) (a first : X)
    (others : List X) (hfirst : a ≠ first) (hothers : ∀ v ∈ others, a ≠ v)
    (hopposite : ∃ v ∈ first :: others, M.height a v = 0) :
    M.height a (selectAnchor M a first others) = 0 := by
  sorry

theorem anchored_distance_ultrametric [DecidableEq X] (M : CoalescentDepths X)
    {a b : X} (hab : a ≠ b) (hopposite : M.height a b = 0) (x y z : X) :
    twoAnchorDistance M.support a b x y ≤
      max (twoAnchorDistance M.support a b x z) (twoAnchorDistance M.support a b y z) := by
  sorry

theorem anchored_distance_separation_and_symmetry [DecidableEq X] (M : CoalescentDepths X)
    {a b : X} (hab : a ≠ b) (hopposite : M.height a b = 0) (x y : X) :
    (twoAnchorDistance M.support a b x y = 0 ↔ x = y) ∧
    0 ≤ twoAnchorDistance M.support a b x y ∧
    twoAnchorDistance M.support a b x y = twoAnchorDistance M.support a b y x := by
  sorry

theorem frequency_perturbation_bound [DecidableEq X]
    (p q : X → X → X → ℝ) (a b x y : X) {ε : ℝ} (hε : 0 ≤ ε)
    (close : ∀ u v w, u ≠ v → u ≠ w → v ≠ w → |p u v w - q u v w| ≤ ε) :
    |twoAnchorDistance p a b x y - twoAnchorDistance q a b x y| ≤ (3 / 2 : ℝ) * ε := by
  sorry

theorem log_height_difference (parentDepth childDepth : ℝ) :
    Real.log (Real.exp (-parentDepth)) - Real.log (Real.exp (-childDepth)) =
      childDepth - parentDepth := by
  sorry

end TripletMetric
