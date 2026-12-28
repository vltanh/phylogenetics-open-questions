module

public import FilteredBinary.SingleDefs

@[expose] public noncomputable section

namespace FilteredBinary

/-- Root locations that leave both cherries intact. -/
inductive Placement
  | left
  | right
  | middle

/-- Strict ultrametric order of path fidelities for a root in an open edge. -/
def Clock (q : Coordinates) (j : Placement) : Prop :=
  q.A < q.x ∧ q.C < q.y ∧
    match j with
    | .left => q.A = q.B ∧ q.B < q.C
    | .right => q.C = q.B ∧ q.B < q.A
    | .middle => q.A = q.C ∧ q.A < q.B

/-- Scaled difference between the paths from the left cherry to the other groups. -/
def leftGap (q : Coordinates) (z : ℝ) : ℝ :=
  (1 - r q) * z + t q - s q - h q

def rightGap (q : Coordinates) (z : ℝ) : ℝ :=
  (1 - s q) * fiberY q z + t q - r q + h q

def clockTest (q : Coordinates) (z : ℝ) (j : Placement) : Prop :=
  1 < r q ∧ 1 < s q ∧
    match j with
    | .left => leftGap q z = 0 ∧ 0 < rightGap q z
    | .right => rightGap q z = 0 ∧ 0 < leftGap q z
    | .middle => leftGap q z = rightGap q z ∧ leftGap q z < 0

/-- Singleton outgroup with equal terminal cherry heights. -/
def FlatClock (q : Coordinates) : Prop :=
  Clock q .middle ∧ q.x = q.y

def clockBound (q : Coordinates) : ℝ :=
  max (s q) ((t q - s q) / (s q - 1))

end FilteredBinary
