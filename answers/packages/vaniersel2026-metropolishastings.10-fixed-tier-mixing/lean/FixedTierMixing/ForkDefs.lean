module

public import FixedTierMixing.MarkerDefs
public import FixedTierMixing.EditDefs

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing

open Finset
open scoped Classical

def Fork (A : ArcBag) (L : Finset ℕ) (p : ℕ) : Prop :=
  ∀ c, (p,c) ∈ A → Live A L c

/-- Relocating a marker to the edge entering a different leaf. -/
structure MarkerMove (C : ArcBag) (p t q m c a : ℕ) (L : Finset ℕ) : Prop where
  marker : m ∉ L
  anchor : a ∈ L
  split : t ∉ L
  distinct : t ≠ m
  slots : ∀ v ∈ ({p,q,c,a} : Finset ℕ), v ≠ t ∧ v ≠ m
  free : noExit C t
  unoccupied : noEntry C t
  left : noExit C m
  tip : noEntry C m

end FixedTierMixing
