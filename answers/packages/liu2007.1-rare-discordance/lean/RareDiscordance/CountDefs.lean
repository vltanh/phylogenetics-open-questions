module

public import RareDiscordance.ModelDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace RareDiscordance


variable {m n : ℕ}

def bump (d : Counts m) (g : Fin m) : Counts m :=
  fun x => (if g = x then 1 else 0) + d x

def prepend {X : Type*} (x : X) (z : Fin n → X) : Fin (n + 1) → X :=
  Fin.cons x z

def unitFlags (eps : ℚ) (f : Option (Fin m)) : ℚ :=
  match f with
  | none => 1 - eps
  | some _ => eps

def assignmentPrior (eps : ℚ) (a : Counts m) (z : Fin n → Option (Fin m)) : ℚ :=
  (∏ i, unitFlags eps (z i)) * dirichletMoment a (countFlags z)

def countWeight (a : Counts m) (eps : ℚ) (n d : ℕ) : ℚ :=
  ∑ z : Fin n → Option (Fin m), if total (countFlags z) = d then assignmentPrior eps a z else 0

def binomialWeight (eps : ℚ) (n d : ℕ) : ℚ :=
  n.choose d * eps ^ d * (1 - eps) ^ (n - d)

end RareDiscordance
