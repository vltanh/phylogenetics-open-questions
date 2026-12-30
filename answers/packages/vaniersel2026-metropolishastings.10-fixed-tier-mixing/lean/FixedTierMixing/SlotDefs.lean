module

public import FixedTierMixing.LayerDefs

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing

open Finset
open scoped Classical

/-- Uniform bound for the incidence ratio, including small tiers. -/
def incidenceCap (r : ℕ) := 2048*(r+1)^4

/-- The observations needed from a step placing an endpoint at a leaf.
The recorded leaf labels in one successor topology bound collisions. -/
def PendantStep {V : Type*} (N : V → Finset V) (n r : ℕ) (S T : Finset V) : Prop :=
  ∃ (slot : Finset (Fin n)) (unsafeLabels witness : V → Finset (Fin n))
    (place : V → Fin n → V) (undo : V → Finset V),
    n / (2*r) ≤ slot.card ∧
    (∀ x ∈ S \ T, (unsafeLabels x).card ≤ 2*r) ∧
    (∀ y ∈ T, (witness y).card ≤ 2*r ∧ (undo y).card ≤ 4*r*(2*n+3*r-1)) ∧
    ∀ x ∈ S \ T, ∀ a ∈ slot \ unsafeLabels x,
      let y := place x a
      y ∈ T ∧ (x = y ∨ y ∈ N x) ∧ a ∈ witness y ∧ x ∈ undo y

/-- A rank increase or a deterministic step along a simple ladder route. -/
def SingleStep {V : Type*} (N : V → Finset V) (r : ℕ) (S T : Finset V) : Prop :=
  ∃ (place : V → V) (undo : V → Finset V),
    (∀ y ∈ T, (undo y).card ≤ incidenceCap r) ∧
    ∀ x ∈ S \ T, place x ∈ T ∧ place x ∈ N x ∧ x ∈ undo (place x)

def Staging {V : Type*} (N : V → Finset V) (n r L : ℕ) (S T : Finset V) : Prop :=
  ∃ stage : ℕ → Finset V, stage 0 = S ∧ stage L ⊆ T ∧
    ∀ i < L, SingleStep N r (stage i) (stage (i+1)) ∨
      (0 < r ∧ 8*r^2 ≤ n ∧ PendantStep N n r (stage i) (stage (i+1)))

end FixedTierMixing
