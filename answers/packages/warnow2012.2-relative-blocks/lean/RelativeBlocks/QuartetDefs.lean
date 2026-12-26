module
public import Mathlib

@[expose] public noncomputable section
open Finset
namespace RelativeBlocks

def displays {I E : Type*} (S : Finset E) (C : E → I → Bool) (x y z : I) : Prop :=
  ∃ e ∈ S, C e x = true ∧ C e y = true ∧ C e z = false

def apart {I : Type*} (o x y z : I) : Prop :=
  x ≠ o ∧ y ≠ o ∧ z ≠ o ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z

/-- Oriented edge sides excluding a reference leaf, with all triples resolved. -/
structure Resolved {I E : Type*} (S : Finset E) (C : E → I → Bool) (o : I) : Prop where
  outside : ∀ e ∈ S, C e o = false
  laminar : ∀ e ∈ S, ∀ f ∈ S, ∀ x y z, C e x = true → C e y = true →
    C e z = false → C f x = true → C f z = true → C f y = true
  binary : ∀ x y z, apart o x y z →
    displays S C x y z ∨ displays S C x z y ∨ displays S C y z x

def splitCost {I : Type*} (A : I → Bool) (w : ℝ) (x y : I) : ℝ :=
  if A x = A y then 0 else w

def splitMetric {I E : Type*} (S : Finset E) (C : E → I → Bool) (w : E → ℝ) (p : I × I) : ℝ :=
  ∑ e ∈ S, splitCost (C e) (w e) p.1 p.2

def rootedTriples {I E : Type*} (S : Finset E) (C : E → I → Bool) (o : I) : I → I → I → Prop :=
  fun x y z => apart o x y z ∧ displays S C x y z

def readTriples {I : Type*} (o : I) (d : I × I → ℝ) : I → I → I → Prop :=
  fun x y z => apart o x y z ∧ d (x,y) + d (z,o) < d (x,z) + d (y,o) ∧
    d (x,y) + d (z,o) < d (y,z) + d (x,o)

end RelativeBlocks
