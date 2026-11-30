import IndependentSwitching.RateDefs

/-! The actual product switching kernel after separating non-half coordinates
from fair-switch coordinates. These are definitions only. -/

open scoped BigOperators
noncomputable section

namespace IndependentSwitching

universe u v w

def halfKernel {I : Type u} {J : Type v} [Fintype I] [Fintype J]
    (p : I → ℝ) (x y : (I → Bool) × (J → Bool)) : ℝ :=
  cubeTransition (Sum.elim p (fun _ : J => (1 / 2 : ℝ)))
    (Sum.elim x.1 x.2) (Sum.elim y.1 y.2)

def sameTransitionRow {S : Type u} (K : S → S → ℝ) (x y : S) : Prop :=
  ∀ z, K x z = K y z

end IndependentSwitching
