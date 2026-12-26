module

public import RareLandscape.Defs

@[expose] public noncomputable section

namespace RareLandscape

open Classical in
def TreeLaw {S X V : Type*} [Fintype V] [Fintype S] [DecidableEq V]
    (T : Tree X V) (pi : S → ℝ) (M : V × V → Matrix S S ℝ) (y : Pattern X S) : ℝ :=
  ∑ η ∈ Finset.univ.filter (LeafMatch T y),
    pi (η T.root) * ∏ e ∈ T.arcs, (M e) (η e.1) (η e.2)

end RareLandscape
