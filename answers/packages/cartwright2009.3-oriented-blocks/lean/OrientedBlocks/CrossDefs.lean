module

public import OrientedBlocks.PgfDefs

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

def crossEqual (f g : Mass) (a b c d : ℝ) : Prop :=
  ∀ z ∈ Set.Ioo (0 : ℝ) 1, ∀ w ∈ Set.Ioo (0 : ℝ) 1,
    a*b*covar f z w*((1+c*pgf g z)*(1+d*pgf g w)) =
      c*d*covar g z w*((1+a*pgf f z)*(1+b*pgf f w))

def proportion (f g : Mass) (a b c d : ℝ) : Prop :=
  ∀ z ∈ Set.Ioo (0 : ℝ) 1,
    (1+b*pgf f z)*(1+c*pgf g z) = (1+a*pgf f z)*(1+d*pgf g z)

end OrientedBlocks
