import MidpointMST.Main

namespace MidpointMSTChallenge
open MidpointMST

theorem weak_cut_iff {α : Type*} (D : TreeDistances α) (S : Set α)
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    WeakCut D S x y ↔ WeakLocal D S x y := by
  exact MidpointMST.weak_cut_iff D S hx hy hxy

theorem strict_cut_iff {α : Type*} (D : TreeDistances α) (S : Set α)
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    StrictCut D S x y ↔ StrictLocal D S x y := by
  exact MidpointMST.strict_cut_iff D S hx hy hxy

theorem midpoint_identity {α : Type*} (D : TreeDistances α) {x y p z : α}
    (hxp : D.d x p = D.d x y / 2)
    (hyp : D.d y p = D.d x y / 2) :
    max (D.d x z) (D.d y z) = D.d x y / 2 + D.d p z := by
  exact MidpointMST.midpoint_identity D hxp hyp

theorem weak_midpoint_iff {α : Type*} (D : TreeDistances α) (S : Set α)
    {x y p : α} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (hxp : D.d x p = D.d x y / 2)
    (hyp : D.d y p = D.d x y / 2) :
    WeakCut D S x y ↔ ∀ z ∈ S, D.d x y / 2 ≤ D.d p z := by
  exact MidpointMST.weak_midpoint_iff D S hx hy hxy hxp hyp

theorem strict_midpoint_iff {α : Type*} (D : TreeDistances α) (S : Set α)
    {x y p : α} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (hxp : D.d x p = D.d x y / 2)
    (hyp : D.d y p = D.d x y / 2) :
    StrictCut D S x y ↔ ∀ z ∈ S, z ≠ x → z ≠ y → D.d x y / 2 < D.d p z := by
  exact MidpointMST.strict_midpoint_iff D S hx hy hxy hxp hyp

theorem same_direction_trans {α : Type*} (D : TreeDistances α) {p a b c : α} {r : ℝ}
    (ha : D.d a p = r) (hb : D.d b p = r) (hc : D.d c p = r)
    (hab : D.d a b < 2*r) (hbc : D.d b c < 2*r) :
    D.d a c < 2*r := by
  exact MidpointMST.same_direction_trans D ha hb hc hab hbc

theorem cross_direction_eq {α : Type*} (D : TreeDistances α) {p a b : α} {r : ℝ}
    (ha : D.d a p = r) (hb : D.d b p = r)
    (hnot : ¬ D.d a b < 2*r) :
    D.d a b = 2*r := by
  exact MidpointMST.cross_direction_eq D ha hb hnot

theorem interior_contact_location (ell a b t : ℝ) :
    a + t = b + (ell - t) ↔ 2*t = ell + b - a := by
  exact MidpointMST.interior_contact_location ell a b t

theorem interior_contact_weight (ell a b t : ℝ) (h : a + t = b + (ell - t)) :
    2*(a + t) = ell + a + b := by
  exact MidpointMST.interior_contact_weight ell a b t h

end MidpointMSTChallenge
