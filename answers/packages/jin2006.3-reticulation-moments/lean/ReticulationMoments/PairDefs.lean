module

public import ReticulationMoments.Defs

set_option autoImplicit false

@[expose] public section

namespace ReticulationMoments

open MeasureTheory Finset

noncomputable section

variable {R I : Type} {X : I → Type}

abbrev Base := Fin 4

def jc (t : ℝ) (a b : Base) := (if a = b then t else 0) + (1-t)/4

def pairLaw (t : ℝ) (x : Base × Base) := jc t x.1 x.2 / 4

def transfer (u : Bool) (x : Base × Base) : ℝ :=
  ∑ r : Base, (1/4 : ℝ) * ∑ a : Base, jc (1/2) r a * jc (1/2) a x.1 *
    (if u then jc (1/2) a x.2 else ∑ b : Base, jc (1/2) r b * jc (1/2) b x.2)

end

end ReticulationMoments
