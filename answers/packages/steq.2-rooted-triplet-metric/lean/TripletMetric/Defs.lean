module

public import Mathlib

@[expose] public section

namespace TripletMetric

-- Similarities are root depths of pairwise MRCAs. The diagonal can be the
-- actual leaf depth, so the three-point condition can include repeated labels.
structure CoalescentDepths (X : Type) where
  height : X → X → ℝ
  support : X → X → X → ℝ
  symmetric : ∀ x y, height x y = height y x
  nonnegative : ∀ x y, 0 ≤ height x y
  threePoint : ∀ x y z, min (height x z) (height y z) ≤ height x y
  tripletFormula : ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
    support x y z =
      if max (height x z) (height y z) < height x y then
        1 - (2 / 3 : ℝ) * Real.exp (height x z - height x y)
      else (1 / 3 : ℝ) *
        Real.exp (height x y - max (height x z) (height y z))

variable {X : Type}

/-- Retain the taxon with the smaller depth to the first anchor. -/
noncomputable def keepShallower (M : CoalescentDepths X) (a x y : X) : X :=
  if M.support a x y > M.support a y x then y else x

noncomputable def selectAnchor (M : CoalescentDepths X) (a first : X) (others : List X) : X :=
  others.foldl (keepShallower M a) first

variable [DecidableEq X]

noncomputable def witness (p : X → X → X → ℝ) (x y z : X) : ℝ :=
  if x = z ∨ y = z then (1 / 3 : ℝ) else p x y z

noncomputable def twoAnchorDistance (p : X → X → X → ℝ) (a b x y : X) : ℝ :=
  if x = y then 0
  else (3 / 2 : ℝ) * (1 - max (1 / 3 : ℝ) (max (witness p x y a) (witness p x y b)))

end TripletMetric
