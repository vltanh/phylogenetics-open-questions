module

public import BlobIsomorphism.ShapeDefs

set_option autoImplicit false

@[expose] public section

namespace BlobIsomorphism

variable {V : Type}

open scoped Classical

/-- The root has two children which may coincide. -/
def rootLink (p q x y : V) : Prop := x = p ∧ y = q ∨ x = q ∧ y = p

/-- Ordinary arc multiplicities and a topological order with the root removed.
    The root's children are `p,q`. A reticulation head has a second incoming occurrence. -/
structure Partner (G : Network V) (p q : V) (A : V → V → ℕ) (d : V → ℕ) : Prop where
  order : ∀ u v, 0 < A u v → d u < d v
  parent : ∀ u, u ≠ p → u ≠ q → ∃ v, 0 < A v u
  child : ∀ u, G.label u = none → ∃ v, 0 < A u v
  suppress : ∀ x y, x ≠ y → multiplicity G x y =
    A x y + A y x + (if rootLink p q x y then 1 else 0)
  direction : ∀ x y, x ≠ y → 0 < (G.edge x y).2 → 0 < A x y ∨ rootLink p q x y
  secondRoot : ∀ x y, 0 < (G.edge x y).2 → (y = p ∨ y = q) → p ≠ q → ∃ z, 0 < A z y
  second : ∀ x y, 0 < (G.edge x y).2 → y ≠ p → y ≠ q → ∀ z,
    A z y = 1 → ∃ w, w ≠ z ∧ 0 < A w y

/-- Binary rooted-partner data with a ranked reference taxon. -/
structure Input (G : Network V) (a : V) : Prop where
  anchor : G.label a = some 0
  unique : ∀ x y i, G.label x = some i → G.label y = some i → x = y
  symm : UndirectedSymm G
  branch : ∀ x, G.label x = none → degree G x = 3
  taxon : ∀ x, G.label x ≠ none → degree G x ≤ 1
  partner : ∃ p q A d, Partner G p q A d

end BlobIsomorphism
