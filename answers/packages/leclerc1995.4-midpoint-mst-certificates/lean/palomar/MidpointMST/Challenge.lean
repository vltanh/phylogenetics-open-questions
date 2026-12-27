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

namespace MidpointMSTChallenge
open MidpointMST

theorem weak_cut_iff {α : Type*} (D : TreeDistances α) (S : Set α)
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    WeakCut D S x y ↔ WeakLocal D S x y := by
  sorry

theorem strict_cut_iff {α : Type*} (D : TreeDistances α) (S : Set α)
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    StrictCut D S x y ↔ StrictLocal D S x y := by
  sorry

theorem midpoint_identity {α : Type*} (D : TreeDistances α) {x y p z : α}
    (hxp : D.d x p = D.d x y / 2)
    (hyp : D.d y p = D.d x y / 2) :
    max (D.d x z) (D.d y z) = D.d x y / 2 + D.d p z := by
  sorry

theorem weak_midpoint_iff {α : Type*} (D : TreeDistances α) (S : Set α)
    {x y p : α} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (hxp : D.d x p = D.d x y / 2)
    (hyp : D.d y p = D.d x y / 2) :
    WeakCut D S x y ↔ ∀ z ∈ S, D.d x y / 2 ≤ D.d p z := by
  sorry

theorem strict_midpoint_iff {α : Type*} (D : TreeDistances α) (S : Set α)
    {x y p : α} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (hxp : D.d x p = D.d x y / 2)
    (hyp : D.d y p = D.d x y / 2) :
    StrictCut D S x y ↔ ∀ z ∈ S, z ≠ x → z ≠ y → D.d x y / 2 < D.d p z := by
  sorry

theorem same_direction_trans {α : Type*} (D : TreeDistances α) {p a b c : α} {r : ℝ}
    (ha : D.d a p = r) (hb : D.d b p = r) (hc : D.d c p = r)
    (hab : D.d a b < 2*r) (hbc : D.d b c < 2*r) :
    D.d a c < 2*r := by
  sorry

theorem cross_direction_eq {α : Type*} (D : TreeDistances α) {p a b : α} {r : ℝ}
    (ha : D.d a p = r) (hb : D.d b p = r)
    (hnot : ¬ D.d a b < 2*r) :
    D.d a b = 2*r := by
  sorry

theorem interior_contact_location (ell a b t : ℝ) :
    a + t = b + (ell - t) ↔ 2*t = ell + b - a := by
  sorry

theorem interior_contact_weight (ell a b t : ℝ) (h : a + t = b + (ell - t)) :
    2*(a + t) = ell + a + b := by
  sorry

end MidpointMSTChallenge
