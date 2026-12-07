module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

open scoped BigOperators

namespace CensoredEnds

def observedMass {U V X Y : Type} [Fintype U] [Fintype V]
    (p : U × V → ℝ) (left : U → X → ℝ) (right : V → Y → ℝ) (z : X × Y) : ℝ :=
  ∑ uv : U × V, p uv * (left uv.1 z.1 * right uv.2 z.2)

end CensoredEnds
