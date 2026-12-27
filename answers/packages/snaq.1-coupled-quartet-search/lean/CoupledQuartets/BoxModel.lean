module

public import CoupledQuartets.Model
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Data.Fintype.Sum

@[expose] public section

noncomputable section

namespace CoupledQuartets


abbrev Point (v : ℕ) := Parameter v → ℝ

def unitCube (v : ℕ) : Set (Point v) := Set.Icc 0 1

/-- The first point supplies routing and survival factors. The second supplies merger factors. -/
def envelope {v : ℕ} (shape : Network v) (b : Bool) (x y : Point v) :
    ℕ → QuartetState v → Resolution → ℝ
  | 0, _, _ => 1/3
  | k + 1, s, i =>
    if (latest s).val = 0 then 1/3 else
      ∑ a : Label → Slot, allocationMass (realize shape x) b s a *
        (hit (realize shape y) s a 0 i + keep (realize shape x) s a 0 *
          hit (realize shape y) s a 1 i +
          keep (realize shape x) s a 0 * keep (realize shape x) s a 1 *
            envelope shape b x y k (advance shape s a) i)

def imageBound {v q : ℕ} (shape : Network v) (common : Bool) (rows : Fin q → QuartetState v)
    (x y : Point v) : CFTable q :=
  fun r => envelope shape common x y (4*v) (rows r)

def scoreBound {v q : ℕ} (shape : Network v) (common : Bool) (rows : Fin q → QuartetState v)
    (c : Counts q) (x y : Point v) :=
  score c (imageBound shape common rows x y)

def contains {v : ℕ} (D : Set (Point v)) (boxes : Set (Point v × Point v)) : Prop :=
  ∀ z ∈ D, ∃ m ∈ boxes, m.1 ≤ z ∧ z ≤ m.2

end CoupledQuartets
