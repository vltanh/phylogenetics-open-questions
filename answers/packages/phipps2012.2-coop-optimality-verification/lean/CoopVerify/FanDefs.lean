module

public import CoopVerify.Defs

set_option autoImplicit false

@[expose] public section

namespace CoopVerify

open Finset
open scoped NNReal BigOperators

noncomputable section

open scoped Classical

def Via (G : Graph) (x y : Vertex) (w : ℝ≥0) (z : Vertex) : Prop :=
  ∃ p q, PathWeight G x z p ∧ PathWeight G z y q ∧ p + q = w

def OneComponent (G : Graph) : Prop :=
  ∀ x ∈ vertices G, ∀ y ∈ vertices G, Connected G x y

def Fits {α : Type} (G : Graph) (f : α → Vertex) (D : α → α → ℝ≥0) : Prop :=
  (∀ i, f i ∈ vertices G) ∧ ∀ i j, IsDistance G (f i) (f j) (D i j)

/-- The cross-family conditions separate the two fans, including zero-length spokes. -/
structure FanWitness {α : Type} (D : α → α → ℝ≥0) (k : ℕ) where
  u : α
  v : α
  s : Fin k → α
  t : Fin k → α
  spokes : ∀ i j, Repels D u (s i) v (t j)
  connectors : ∀ i j, i ≠ j → Repels D (s i) (t i) (s j) (t j)

def internal (G : Graph) (A : Finset Vertex) :=
  G.toFinset.filter fun e => e.left ∈ A ∧ e.right ∈ A

end
end CoopVerify
