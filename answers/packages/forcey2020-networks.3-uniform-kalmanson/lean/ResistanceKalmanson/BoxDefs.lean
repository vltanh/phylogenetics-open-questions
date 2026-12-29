module

public import ResistanceKalmanson.Defs

@[expose] public section

namespace ResistanceKalmanson
open SimpleGraph

attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V]

def Box (G : SimpleGraph V) (l u w : Sym2 V → ℝ) : Prop :=
  ∀ e ∈ G.edgeFinset, l e ≤ w e ∧ w e ≤ u e

def Extreme (G : SimpleGraph V) (l u w : Sym2 V → ℝ) : Prop :=
  ∀ e ∈ G.edgeFinset, w e = l e ∨ w e = u e

end ResistanceKalmanson
