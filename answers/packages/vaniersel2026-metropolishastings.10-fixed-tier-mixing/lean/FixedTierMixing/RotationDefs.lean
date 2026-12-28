module

public import FixedTierMixing.NetworkDefs

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing

open Finset
open scoped Classical

/-- Charge a coordinate edit to the sets at its two endpoint words.
The cap counts word-coordinate pairs across all coordinates. -/
def ChargedPaths {V : Type*} {m : ℕ} {A : Fin m → Type*} [∀ i, Fintype (A i)]
    (N : V → Finset V) (J : Codes A → V) (k : ℕ) : Prop :=
  ∃ D : Fin m → Codes A → Finset V,
    (∀ i x y, (∀ j, j ≠ i → x j = y j) → Reach N (D i x ∪ D i y) 3 (J x) (J y)) ∧
    ∀ v, (univ.filter fun p : Fin m × Codes A => v ∈ D p.1 p.2).card ≤ k

noncomputable def rotationFactor (n r : ℕ) (ratio p : ℝ) : ℝ :=
  1 + ratio * (maxArcs n r : ℝ)^2 / p * (4 + 2 * (incidenceCap r : ℝ))^(4*r+2) *
    (1 + 12 * (n+2*r : ℕ) * (2^r : ℕ))

end FixedTierMixing
