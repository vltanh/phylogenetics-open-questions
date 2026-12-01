import Mathlib

namespace MidpointMST

/-- Symmetric positive tree distances, expressed through the four-point inequality.
The domain may include interior points of the geometric tree. -/
structure TreeDistances (α : Type*) where
  d : α → α → ℝ
  symm : ∀ a b, d a b = d b a
  diag : ∀ a, d a a = 0
  pos : ∀ a b, a ≠ b → 0 < d a b
  triangle : ∀ a b c, d a c ≤ d a b + d b c
  four : ∀ a b c e, d a b + d c e ≤ max (d a c + d b e) (d a e + d b c)

def WeakLocal {α : Type*} (D : TreeDistances α) (S : Set α) (x y : α) : Prop :=
  ∀ z ∈ S, D.d x y ≤ max (D.d x z) (D.d y z)

def StrictLocal {α : Type*} (D : TreeDistances α) (S : Set α) (x y : α) : Prop :=
  ∀ z ∈ S, z ≠ x → z ≠ y → D.d x y < max (D.d x z) (D.d y z)

def WeakCut {α : Type*} (D : TreeDistances α) (S : Set α) (x y : α) : Prop :=
  ∃ C : Set α, x ∈ C ∧ y ∉ C ∧
    ∀ u ∈ S, ∀ v ∈ S, u ∈ C → v ∉ C → D.d x y ≤ D.d u v

def StrictCut {α : Type*} (D : TreeDistances α) (S : Set α) (x y : α) : Prop :=
  ∃ C : Set α, x ∈ C ∧ y ∉ C ∧
    ∀ u ∈ S, ∀ v ∈ S, u ∈ C → v ∉ C →
      (u ≠ x ∨ v ≠ y) → D.d x y < D.d u v

def Side {α : Type*} (D : TreeDistances α) (x y : α) : Set α :=
  {u | D.d x u < D.d y u}

end MidpointMST
