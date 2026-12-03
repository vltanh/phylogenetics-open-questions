import Mathlib

open MeasureTheory
open scoped BigOperators
set_option autoImplicit false

namespace CollapsedTrajectory

def edgeFlow (A B rx gx ry gy : ℝ) : ℝ :=
  min (A * rx * gy) (B * gx * ry)

noncomputable def variational {X : Type} (pair energy : X → ℝ) : EReal :=
  sSup (Set.range (fun h : X => ((2 * pair h - energy h : ℝ) : EReal)))

noncomputable def homogeneous : List ℝ → ℕ → ℝ
  | [], k => if k = 0 then 1 else 0
  | d :: ds, k => ∑ j ∈ Finset.range (k+1), d^j * homogeneous ds (k-j)

noncomputable def poissonTail (delta : ℝ) (k : ℕ) : ℝ :=
  ∑' j : ℕ, delta^(k+1+j) / ((k+1+j).factorial : ℝ)

noncomputable def exponentialEnvelope (delta : ℝ) (k : ℕ) : ℝ :=
  (delta^(k+1) / ((k+1).factorial : ℝ)) / (1 - delta / ((k : ℝ)+2))

noncomputable def uniformOverlap (A B : ℝ) (r g : ℝ → ℝ) : ℝ :=
  ∫ u in Set.Icc (0 : ℝ) 1,
    ∫ v in Set.Icc (0 : ℝ) 1, min (A * r u) (B * g v)

noncomputable def truncatedExp (rate t : ℝ) : ℝ :=
  rate * Real.exp (-rate*t) / (1 - Real.exp (-rate))

end CollapsedTrajectory
