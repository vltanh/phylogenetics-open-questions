module

public import StickyStar.Defs

@[expose] public section
namespace StickyStar

def spike {X : Type*} [DecidableEq X] (a b : X) (t : ℝ) : Array X :=
  fun i j => if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then t else 0

end StickyStar
