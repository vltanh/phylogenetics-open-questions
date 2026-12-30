module

public import StarMoments.StarDefs

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

abbrev Locations (k m : ℕ) := ((Fin k × Bool) ⊕ Fin m)
abbrev Index (k m : ℕ) := Fin k ⊕ (Fin k × Fin m)
abbrev Choices (k m : ℕ) := Fin k → Fin m → Bool

variable {n k m : ℕ}

def matching (f : Locations k m ↪ Fin n) (i : Fin k) : Subsets n :=
  {f (.inl (i,false)),f (.inl (i,true))}

def spoke (f : Locations k m ↪ Fin n) (i : Fin k) (j : Fin m) (b : Bool) : Subsets n :=
  {f (.inl (i,b)),f (.inr j)}

def edges (f : Locations k m ↪ Fin n) (a : Choices k m) : Index k m → Subsets n
  | .inl i => matching f i
  | .inr (i,j) => spoke f i j (a i j)

def total (k m : ℕ) : ℝ := Fintype.card (Index k m)

def outsidePoint (f : Locations k m ↪ Fin n) (a : Choices k m) (A : Subsets n) : ℝ :=
  ((∑ e, endpointProfile (edges f a e) A) - endpointProfile ∅ A) / (total k m - 1)

def meanProfile (p q : Profile n) := fun A => (p A + q A) / 2

end StarMoments
