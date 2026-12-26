import MidpointMST.Defs

namespace MidpointMST

theorem cross_bound {α : Type*} (D : TreeDistances α) {x y u v : α}
    (hu : D.d x u < D.d y u) (hv : D.d y v ≤ D.d x v) :
    D.d y u + D.d x v ≤ D.d x y + D.d u v := by
  have hh := D.four y u x v
  rw [D.symm y x, D.symm u x] at hh
  rcases le_max_iff.mp hh with h | h
  · exact h
  · linarith

theorem side_x {α : Type*} (D : TreeDistances α) {x y : α}
    (hxy : x ≠ y) : x ∈ Side D x y := by
  change D.d x x < D.d y x
  rw [D.diag, D.symm y x]
  exact D.pos x y hxy

theorem side_y {α : Type*} (D : TreeDistances α) {x y : α}
    (hxy : x ≠ y) : y ∉ Side D x y := by
  change ¬ D.d x y < D.d y y
  rw [D.diag]
  exact not_lt_of_ge (le_of_lt (D.pos x y hxy))

theorem weak_cut_iff {α : Type*} (D : TreeDistances α) (S : Set α)
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    WeakCut D S x y ↔ WeakLocal D S x y := by
  classical
  unfold WeakCut WeakLocal
  constructor
  · rintro ⟨C, hxC, hyC, hc⟩ z hz
    by_cases hzC : z ∈ C
    · have h := hc z hz y hy hzC hyC
      rw [D.symm z y] at h
      exact h.trans (le_max_right _ _)
    · exact (hc x hx z hz hxC hzC).trans (le_max_left _ _)
  · intro h
    refine ⟨Side D x y, side_x D hxy, side_y D hxy, ?_⟩
    intro u hu v hv huC hvC
    have hu' : D.d x u < D.d y u := huC
    have hv' : D.d y v ≤ D.d x v :=
      le_of_not_gt (show ¬ D.d x v < D.d y v from hvC)
    have hU := h u hu
    have hV := h v hv
    rw [max_eq_right (le_of_lt hu')] at hU
    rw [max_eq_left hv'] at hV
    linarith [cross_bound D hu' hv']

theorem strict_cut_iff {α : Type*} (D : TreeDistances α) (S : Set α)
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    StrictCut D S x y ↔ StrictLocal D S x y := by
  classical
  unfold StrictCut StrictLocal
  constructor
  · rintro ⟨C, hxC, hyC, hc⟩ z hz hzx hzy
    by_cases hzC : z ∈ C
    · have h := hc z hz y hy hzC hyC (Or.inl hzx)
      rw [D.symm z y] at h
      exact lt_of_lt_of_le h (le_max_right _ _)
    · exact lt_of_lt_of_le (hc x hx z hz hxC hzC (Or.inr hzy)) (le_max_left _ _)
  · intro h
    refine ⟨Side D x y, side_x D hxy, side_y D hxy, ?_⟩
    intro u hu v hv huC hvC hne
    have hu' : D.d x u < D.d y u := huC
    have hv' : D.d y v ≤ D.d x v :=
      le_of_not_gt (show ¬ D.d x v < D.d y v from hvC)
    have huy : u ≠ y := by
      intro he
      subst u
      exact side_y D hxy huC
    have hvx : v ≠ x := by
      intro he
      subst v
      exact hvC (side_x D hxy)
    have huStrict (hux : u ≠ x) : D.d x y < D.d y u := by
      have hh := h u hu hux huy
      rwa [max_eq_right (le_of_lt hu')] at hh
    have hvStrict (hvy : v ≠ y) : D.d x y < D.d x v := by
      have hh := h v hv hvx hvy
      rwa [max_eq_left hv'] at hh
    have huWeak : D.d x y ≤ D.d y u := by
      by_cases hux : u = x
      · subst u
        rw [D.symm y x]
      · exact le_of_lt (huStrict hux)
    have hvWeak : D.d x y ≤ D.d x v := by
      by_cases hvy : v = y
      · subst v
        exact le_rfl
      · exact le_of_lt (hvStrict hvy)
    have hcross := cross_bound D hu' hv'
    rcases hne with hux | hvy
    · linarith [huStrict hux]
    · linarith [hvStrict hvy]

theorem midpoint_identity {α : Type*} (D : TreeDistances α) {x y p z : α}
    (hxp : D.d x p = D.d x y / 2)
    (hyp : D.d y p = D.d x y / 2) :
    max (D.d x z) (D.d y z) = D.d x y / 2 + D.d p z := by
  apply le_antisymm
  · apply max_le
    · linarith [D.triangle x p z]
    · linarith [D.triangle y p z]
  · have hh := D.four x y p z
    rcases le_max_iff.mp hh with hh | hh
    · have hm := le_max_right (D.d x z) (D.d y z)
      linarith
    · have hm := le_max_left (D.d x z) (D.d y z)
      linarith

theorem weak_midpoint_iff {α : Type*} (D : TreeDistances α) (S : Set α)
    {x y p : α} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (hxp : D.d x p = D.d x y / 2)
    (hyp : D.d y p = D.d x y / 2) :
    WeakCut D S x y ↔ ∀ z ∈ S, D.d x y / 2 ≤ D.d p z := by
  rw [weak_cut_iff D S hx hy hxy]
  unfold WeakLocal
  constructor
  · intro h z hz
    have hh := h z hz
    rw [midpoint_identity D (z := z) hxp hyp] at hh
    linarith
  · intro h z hz
    rw [midpoint_identity D (z := z) hxp hyp]
    linarith [h z hz]

theorem strict_midpoint_iff {α : Type*} (D : TreeDistances α) (S : Set α)
    {x y p : α} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (hxp : D.d x p = D.d x y / 2)
    (hyp : D.d y p = D.d x y / 2) :
    StrictCut D S x y ↔ ∀ z ∈ S, z ≠ x → z ≠ y → D.d x y / 2 < D.d p z := by
  rw [strict_cut_iff D S hx hy hxy]
  unfold StrictLocal
  constructor
  · intro h z hz hzx hzy
    have hh := h z hz hzx hzy
    rw [midpoint_identity D (z := z) hxp hyp] at hh
    linarith
  · intro h z hz hzx hzy
    rw [midpoint_identity D (z := z) hxp hyp]
    linarith [h z hz hzx hzy]

theorem same_direction_trans {α : Type*} (D : TreeDistances α) {p a b c : α} {r : ℝ}
    (ha : D.d a p = r) (hb : D.d b p = r) (hc : D.d c p = r)
    (hab : D.d a b < 2*r) (hbc : D.d b c < 2*r) :
    D.d a c < 2*r := by
  have hh := D.four a c b p
  rw [D.symm c b] at hh
  rcases le_max_iff.mp hh with hh | hh <;> linarith

theorem cross_direction_eq {α : Type*} (D : TreeDistances α) {p a b : α} {r : ℝ}
    (ha : D.d a p = r) (hb : D.d b p = r)
    (hnot : ¬ D.d a b < 2*r) :
    D.d a b = 2*r := by
  have hh := D.triangle a p b
  rw [D.symm p b] at hh
  have hlo := le_of_not_gt hnot
  linarith

theorem interior_contact_location (ell a b t : ℝ) :
    a + t = b + (ell - t) ↔ 2*t = ell + b - a := by
  constructor <;> intro h <;> linarith

theorem interior_contact_weight (ell a b t : ℝ) (h : a + t = b + (ell - t)) :
    2*(a + t) = ell + a + b := by
  linarith

end MidpointMST
