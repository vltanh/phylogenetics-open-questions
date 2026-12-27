module

public import Mathlib

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing

variable {V : Type*}

noncomputable def offDiagWeight (adjacent : V → V → Prop)
    (degree : V → ℕ) (x y : V) : ℝ := by
  classical
  exact if adjacent x y then 1 / (2 * (max (degree x) (degree y) : ℝ)) else 0

def ball [DecidableEq V] (neighbors : V → Finset V) : ℕ → V → Finset V
  | 0, x => {x}
  | L + 1, x => insert x ((neighbors x).biUnion (ball neighbors L))

def ballBound (degree depth : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (depth + 1), degree ^ i

end FixedTierMixing
