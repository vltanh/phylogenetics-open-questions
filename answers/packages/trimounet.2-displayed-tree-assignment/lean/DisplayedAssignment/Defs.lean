module

public import Mathlib

@[expose] public section

namespace DisplayedAssignment

open scoped BigOperators

noncomputable def score {B : Type} [Fintype B] (fixed : ℝ)
    (loss : B → Bool → ℝ) (z : B → Bool) : ℝ :=
  fixed + ∑ b, loss b (z b)

noncomputable def optimalScore {B : Type} [Fintype B] (fixed : ℝ)
    (loss : B → Bool → ℝ) : ℝ :=
  fixed + ∑ b, min (loss b false) (loss b true)

noncomputable def forcingCost {B : Type} (loss : B → Bool → ℝ)
    (b : B) (x : Bool) : ℝ :=
  loss b x - min (loss b false) (loss b true)

abbrev Profile (B S : Type) := S ⊕ (B × (Bool → S))

def resolution {B S : Type} (a : Profile B S) (z : B → Bool) : S :=
  match a with
  | .inl c => c
  | .inr (b, f) => f (z b)

noncomputable def fixedCost {B S : Type} (a : Profile B S) (loss : S → ℝ) : ℝ :=
  match a with
  | .inl c => loss c
  | .inr _ => 0

noncomputable def gateCost {B S : Type} [DecidableEq B] (a : Profile B S)
    (loss : S → ℝ) (b : B) (x : Bool) : ℝ :=
  match a with
  | .inl _ => 0
  | .inr (u, f) => if b = u then loss (f x) else 0

end DisplayedAssignment
