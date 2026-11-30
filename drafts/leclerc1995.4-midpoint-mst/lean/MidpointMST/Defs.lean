import Mathlib

open scoped BigOperators

namespace MidpointMST

variable {X : Type*}

def FourPoint (d : X → X → ℝ) : Prop :=
  ∀ a b c e, d a b + d c e ≤ max (d a c + d b e) (d a e + d b c)

def NoBlocker (d : X → X → ℝ) (x y : X) : Prop :=
  ∀ z, d x y ≤ max (d x z) (d y z)

def LightCut (d : X → X → ℝ) (x y : X) : Prop :=
  ∃ A : X → Prop, A x ∧ ¬ A y ∧
    ∀ u v, A u → ¬ A v → d x y ≤ d u v

def ShortReach (d : X → X → ℝ) (r : ℝ) (x y : X) : Prop :=
  Relation.ReflTransGen (fun u v => d u v < r) x y

def wordMass {I : Type*} [Fintype I] (a : I → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => ∑ i, a i * wordMass a n

end MidpointMST
