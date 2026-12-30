module

public import FixedTierMixing.ChainDefs

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing

open Finset
open scoped Classical

variable {V T : Type*} [Fintype V]

noncomputable def green (P : Kernel V) (μ f g : V → ℝ) : ℝ :=
  ∑ x, μ x * g x * (f x - act P f x)

/-- Boundary values and the first-step equations for hitting the image of J. -/
structure Hitting (P : Kernel V) (J : T → V) (A : V → T → ℝ) : Prop where
  boundary : ∀ t u, A (J t) u = if t = u then 1 else 0
  outside : ∀ x, x ∉ Set.range J → ∀ t, act P (fun y => A y t) x = A x t

noncomputable def induced (P : Kernel V) (J : T → V) (A : V → T → ℝ) : Kernel T :=
  fun t u => act P (fun y => A y u) (J t)

noncomputable def extension [Fintype T] (A : V → T → ℝ) (f : T → ℝ) (x : V) :=
  ∑ t, A x t * f t

end FixedTierMixing
