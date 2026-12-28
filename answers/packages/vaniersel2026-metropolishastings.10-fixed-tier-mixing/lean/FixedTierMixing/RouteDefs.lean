module

public import FixedTierMixing.ChainDefs

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing

open Finset
open scoped Classical

variable {V : Type*}

/-- A walk of length at most the budget. Its departure vertices lie in S. -/
inductive Reach (N : V → Finset V) (S : Finset V) : ℕ → V → V → Prop
  | same {l x} : Reach N S l x x
  | cons {l x y z} (hx : x ∈ S) (hy : y ∈ N x) (w : Reach N S l y z) :
      Reach N S (l+1) x z

structure MoveGraph (N : V → Finset V) (d : ℕ) : Prop where
  symm : ∀ x y, y ∈ N x → x ∈ N y
  degree : ∀ x, (N x).card ≤ d

variable [Fintype V]

def EdgeFloor (P : Kernel V) (μ : V → ℝ) (N : V → Finset V) (b : ℝ) : Prop :=
  ∀ x, ∀ y ∈ N x, b ≤ μ x * P x y

/-- Every state is within the prescribed radius of a tree image. -/
def Routes {T : Type*} (N : V → Finset V) (J : T → V) (L : ℕ) : Prop :=
  ∀ x, ∃ u, Reach N univ L x (J u)

variable {T : Type*} [Fintype T] [DecidableEq V]

/-- Direct transitions and root-edge updates inside a fixed underlying shape. -/
structure TreeLift (N : V → Finset V) (J : T → V) (K U : Kernel T)
    (shape : T → Finset T) (B : ℕ) (α : ℝ) : Prop where
  inject : Function.Injective J
  nonnegative : ∀ x y, 0 ≤ U x y
  below : ∀ x y, U x y ≤ K x y
  direct : ∀ x y, x ≠ y → U x y < K x y → J y ∈ N (J x)
  root : ∀ x, ∑ y, U x y ≤ α
  size : ∀ x, (shape x).card ≤ B
  share : ∀ x y, y ∈ shape x → x ∈ shape y
  transport : ∀ x y, 0 < U x y → Reach N ((shape x).image J) B (J x) (J y)

end FixedTierMixing
