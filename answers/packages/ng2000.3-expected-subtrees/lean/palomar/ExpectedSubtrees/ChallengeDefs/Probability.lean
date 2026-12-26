import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

set_option autoImplicit false

namespace ExpectedSubtrees
section
variable {K Ω : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev Atoms (K Ω : Type) := List (K × Ω)

def mass (xs : Atoms K Ω) (P : Ω → Prop) : K :=
  match xs with
  | [] => 0
  | (w, x) :: rest => (if P x then w else 0) + mass rest P

def Nonnegative (xs : Atoms K Ω) : Prop := ∀ a ∈ xs, 0 ≤ a.1

def Probability (xs : Atoms K Ω) : Prop := Nonnegative xs ∧ mass xs (fun _ => True) = 1

def AlmostSure (xs : Atoms K Ω) (P : Ω → Prop) : Prop :=
  ∀ a ∈ xs, 0 < a.1 → P a.2

def mapAtoms {Ξ : Type} (f : Ω → Ξ) (xs : Atoms K Ω) : Atoms K Ξ :=
  xs.map (fun a => (a.1, f a.2))

end
end
end ExpectedSubtrees
