module

public import FixedTierMixing.RouteDefs

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing

open Finset
open scoped Classical

noncomputable def comparisonFactor (d L B : ℕ) (α A high floor : ℝ) : ℝ :=
  2 * high * ballBound d L * ((L : ℝ) + A * (1 + α * (B : ℝ)^2)) / floor

variable {V : Type*} [Fintype V]

structure Supported (N : V → Finset V) (Q : Kernel V) (δ : ℝ) : Prop where
  distinct : ∀ x, x ∉ N x
  proposal : ∀ x, ∀ y ∈ N x, δ ≤ Q x y

def boundedLaw (μ : V → ℝ) (lo hi : ℝ) : Prop :=
  (∑ x, μ x) = 1 ∧ ∀ x, lo ≤ μ x ∧ μ x ≤ hi

end FixedTierMixing
