import OpenBookHulls.Defs

namespace OpenBookHulls

variable {d : ℕ}

@[simp] theorem crossing_height (p q : Point d) : (crossing p q).2 = 0 := rfl

theorem crossing_comm (p q : Point d) : crossing p q = crossing q p := by
  simp [crossing, add_comm]

theorem crossing_zero_left {p q : Point d} (hp : p.2 = 0) (hq : 0 < q.2) :
    crossing p q = p := by
  apply Prod.ext
  · simp [crossing, hp, ne_of_gt hq]
  · exact hp.symm

theorem crossing_zero_right {p q : Point d} (hp : 0 < p.2) (hq : q.2 = 0) :
    crossing p q = q := by
  rw [crossing_comm]
  exact crossing_zero_left hq hp

theorem nonnegative_convex : Convex ℝ {p : Point d | 0 ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  change 0 ≤ a * p.2 + b * q.2
  exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)

theorem hull_nonnegative {S : Set (Point d)} (hS : ∀ p ∈ S, 0 ≤ p.2)
    {p : Point d} (hp : p ∈ convexHull ℝ S) : 0 ≤ p.2 :=
  convexHull_min (t := {p : Point d | 0 ≤ p.2}) hS nonnegative_convex hp

/-- A zero-height convex mixture of nonnegative-height points uses only zero-height
points with positive coefficients. This handles all spine degeneracies. -/
theorem boundary_convex {Z : Set (Point d)} (hZ : Convex ℝ Z) :
    Convex ℝ {p : Point d | 0 ≤ p.2 ∧ (p.2 = 0 → p ∈ Z)} := by
  intro p hp q hq a b ha hb hab
  refine ⟨?_, ?_⟩
  · change 0 ≤ a * p.2 + b * q.2
    exact add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1)
  · intro hzero
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      simpa [ha0, hb1] using hq.2 (by simpa [ha0, hb1] using hzero)
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith
      simpa [hb0, ha1] using hp.2 (by simpa [hb0, ha1] using hzero)
    have hmul : a * p.2 + b * q.2 = 0 := hzero
    have hpNonneg : 0 ≤ a * p.2 := mul_nonneg ha hp.1
    have hqNonneg : 0 ≤ b * q.2 := mul_nonneg hb hq.1
    have hp0 : p.2 = 0 := (mul_eq_zero.mp (show a * p.2 = 0 by linarith)).resolve_left ha0
    have hq0 : q.2 = 0 := (mul_eq_zero.mp (show b * q.2 = 0 by linarith)).resolve_left hb0
    exact hZ (hp.2 hp0) (hq.2 hq0) ha hb hab

theorem hull_boundary {S Z : Set (Point d)} (hZ : Convex ℝ Z)
    (hS : ∀ p ∈ S, 0 ≤ p.2) (hzero : ∀ p ∈ S, p.2 = 0 → p ∈ Z)
    {p : Point d} (hp : p ∈ convexHull ℝ S) (hp0 : p.2 = 0) : p ∈ Z := by
  have h : p ∈ {p : Point d | 0 ≤ p.2 ∧ (p.2 = 0 → p ∈ Z)} :=
    convexHull_min (t := {p : Point d | 0 ≤ p.2 ∧ (p.2 = 0 → p ∈ Z)})
      (fun p hp => ⟨hS p hp, hzero p hp⟩) (boundary_convex hZ) hp
  exact h.2 hp0

/-- The projective averaging identity. It is the reason pairwise crossings suffice
even after arbitrary within-page convex combinations. -/
theorem crossing_mix {p r q : Point d} {a b : ℝ}
    (hp : 0 ≤ p.2) (hr : 0 ≤ r.2) (hq : 0 < q.2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    crossing (a • p + b • r) q =
      (a * (p.2 + q.2) / (a * p.2 + b * r.2 + q.2)) • crossing p q +
      (b * (r.2 + q.2) / (a * p.2 + b * r.2 + q.2)) • crossing r q := by
  have hpq : p.2 + q.2 ≠ 0 := ne_of_gt (by linarith)
  have hrq : r.2 + q.2 ≠ 0 := ne_of_gt (by linarith)
  have hD : a * p.2 + b * r.2 + q.2 ≠ 0 := ne_of_gt (by positivity)
  have hbval : b = 1 - a := by linarith
  subst b
  apply Prod.ext
  · funext j
    change q.2 / (a * p.2 + (1 - a) * r.2 + q.2) *
        (a * p.1 j + (1 - a) * r.1 j) +
        (a * p.2 + (1 - a) * r.2) /
          (a * p.2 + (1 - a) * r.2 + q.2) * q.1 j =
      (a * (p.2 + q.2) / (a * p.2 + (1 - a) * r.2 + q.2)) *
        (q.2 / (p.2 + q.2) * p.1 j + p.2 / (p.2 + q.2) * q.1 j) +
      ((1 - a) * (r.2 + q.2) / (a * p.2 + (1 - a) * r.2 + q.2)) *
        (q.2 / (r.2 + q.2) * r.1 j + r.2 / (r.2 + q.2) * q.1 j)
    field_simp [hpq, hrq, hD]
    ring
  · simp [crossing]

theorem crossing_preimage_convex {Z : Set (Point d)} (hZ : Convex ℝ Z)
    {q : Point d} (hq : 0 < q.2) :
    Convex ℝ {p : Point d | 0 ≤ p.2 ∧ crossing p q ∈ Z} := by
  intro p hp r hr a b ha hb hab
  have hmix : 0 ≤ a * p.2 + b * r.2 := add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hr.1)
  have hD : 0 < a * p.2 + b * r.2 + q.2 := add_pos_of_nonneg_of_pos hmix hq
  refine ⟨?_, ?_⟩
  · change 0 ≤ a * p.2 + b * r.2
    exact hmix
  · rw [crossing_mix hp.1 hr.1 hq ha hb hab]
    apply hZ hp.2 hr.2
    · exact div_nonneg (mul_nonneg ha (add_nonneg hp.1 hq.le)) hD.le
    · exact div_nonneg (mul_nonneg hb (add_nonneg hr.1 hq.le)) hD.le
    · have hbval : b = 1 - a := by linarith
      have hD0 := ne_of_gt hD
      rw [hbval] at hD0 ⊢
      field_simp [hD0]
      ring

theorem crossing_hull_left {S Z : Set (Point d)} (hZ : Convex ℝ Z)
    (hS : ∀ p ∈ S, 0 ≤ p.2) {q : Point d} (hq : 0 < q.2)
    (hcross : ∀ p ∈ S, crossing p q ∈ Z)
    {p : Point d} (hp : p ∈ convexHull ℝ S) : crossing p q ∈ Z := by
  have h : p ∈ {p : Point d | 0 ≤ p.2 ∧ crossing p q ∈ Z} :=
    convexHull_min (t := {p : Point d | 0 ≤ p.2 ∧ crossing p q ∈ Z})
      (fun p hp => ⟨hS p hp, hcross p hp⟩)
      (crossing_preimage_convex hZ hq) hp
  exact h.2

theorem crossing_two_hulls {S T Z : Set (Point d)} (hZ : Convex ℝ Z)
    (hS : ∀ p ∈ S, 0 ≤ p.2) (hT : ∀ q ∈ T, 0 ≤ q.2)
    (hS0 : ∀ p ∈ S, p.2 = 0 → p ∈ Z)
    (hT0 : ∀ q ∈ T, q.2 = 0 → q ∈ Z)
    (hcross : ∀ p ∈ S, ∀ q ∈ T, 0 < p.2 → 0 < q.2 → crossing p q ∈ Z)
    {p q : Point d} (hp : p ∈ convexHull ℝ S) (hq : q ∈ convexHull ℝ T)
    (hqpos : 0 < q.2) : crossing p q ∈ Z := by
  apply crossing_hull_left hZ hS hqpos ?_ hp
  intro x hx
  by_cases hx0 : x.2 = 0
  · rw [crossing_zero_left hx0 hqpos]
    exact hS0 x hx hx0
  have hxpos : 0 < x.2 := lt_of_le_of_ne (hS x hx) (Ne.symm hx0)
  rw [crossing_comm]
  apply crossing_hull_left hZ hT hxpos ?_ hq
  intro y hy
  by_cases hy0 : y.2 = 0
  · rw [crossing_zero_left hy0 hxpos]
    exact hT0 y hy hy0
  have hypos : 0 < y.2 := lt_of_le_of_ne (hT y hy) (Ne.symm hy0)
  rw [crossing_comm]
  exact hcross x hx y hy hxpos hypos

end OpenBookHulls
