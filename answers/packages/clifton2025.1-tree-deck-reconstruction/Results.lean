module
public import OrdinaryRoot
public import MultideckUpper
public import SpineReconstruction
import Mathlib.Tactic
@[expose] public section
namespace TreeReconstruction

/-- On an infinite residue class, recording multiplicities strictly reduces
the card size necessary for uniform recovery. -/
theorem multiplicity_separation (n:ℕ) (start:4≤n) (residue:n%3=2) :
    DeterminesMulti n ((2*n+4)/3) ∧ ¬DeterminesSet n ((2*n+4)/3) :=
  ⟨multideck_two_thirds n start,Spine.set_lower _ _ start (by omega)⟩

end TreeReconstruction
