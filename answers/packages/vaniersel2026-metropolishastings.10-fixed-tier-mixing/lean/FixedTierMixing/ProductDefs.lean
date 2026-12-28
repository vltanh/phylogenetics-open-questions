module

public import FixedTierMixing.BoundDefs

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing

open Finset
open scoped Classical

abbrev Codes {m : ℕ} (A : Fin m → Type*) := ∀ i, A i

def OneEdit {m : ℕ} {A : Fin m → Type*} (x y : Codes A) : Prop :=
  ∃ i, ∀ j, j ≠ i → x j = y j

def Embedding3 {m : ℕ} {A : Fin m → Type*} {V : Type*} [Fintype V]
    (N : V → Finset V) (J : Codes A → V) : Prop :=
  Function.Injective J ∧ ∀ x y, OneEdit x y → Reach N univ 3 (J x) (J y)

noncomputable def productFactor (d L m : ℕ) (high floor : ℝ) : ℝ :=
  2 * high * ballBound d L * ((L : ℝ) + 6 * m * ballBound d 1) / floor

end FixedTierMixing
