import CertifiedStopping.Core

namespace CertifiedStopping
open scoped BigOperators

theorem radius_nonneg {g w : ℝ} (hw : 0 ≤ w) : 0 ≤ certificateRadius g w := by
  unfold certificateRadius
  positivity

/-- The algebraic radius is the largest nonnegative root allowed by the joint inequality. -/
theorem quadratic_implies_radius {r g w : ℝ} (hg : 0 ≤ g)
    (h : 2 * r ^ 2 ≤ g + 2 * r * w) : r ≤ certificateRadius g w := by
  have hd : 0 ≤ w ^ 2 + 2 * g := by positivity
  have hs := Real.sq_sqrt hd
  have hn := Real.sqrt_nonneg (w ^ 2 + 2 * g)
  by_contra hnot
  have ht : Real.sqrt (w ^ 2 + 2 * g) < 2 * r - w := by
    dsimp [certificateRadius] at hnot
    linarith
  have hp : 0 < (2 * r - w - Real.sqrt (w ^ 2 + 2 * g)) *
      (2 * r - w + Real.sqrt (w ^ 2 + 2 * g)) :=
    mul_pos (by linarith) (by linarith)
  nlinarith

theorem radius_quadratic {g w : ℝ} (hg : 0 ≤ g) :
    2 * certificateRadius g w ^ 2 = g + 2 * certificateRadius g w * w := by
  have hs := Real.sq_sqrt (show 0 ≤ w ^ 2 + 2 * g by positivity)
  unfold certificateRadius
  nlinarith

theorem radius_ge_transport {g w : ℝ} (hg : 0 ≤ g) (hw : 0 ≤ w) :
    w ≤ certificateRadius g w := by
  have hs := Real.sq_sqrt (show 0 ≤ w ^ 2 + 2 * g by positivity)
  have hn := Real.sqrt_nonneg (w ^ 2 + 2 * g)
  unfold certificateRadius
  nlinarith

/-- A square-root-free exact predicate for a requested error tolerance. -/
theorem radius_le_iff {g w e : ℝ} (hg : 0 ≤ g) (hw : 0 ≤ w) :
    certificateRadius g w ≤ e ↔ w ≤ e ∧ g ≤ 2 * e * (e - w) := by
  constructor
  · intro h
    have he := le_trans (radius_ge_transport hg hw) h
    have hr := radius_nonneg (g := g) hw
    have hq := radius_quadratic (w := w) hg
    constructor
    · exact he
    · have hp : 0 ≤ (e - certificateRadius g w) * (e + certificateRadius g w - w) :=
        mul_nonneg (sub_nonneg.mpr h) (by linarith)
      nlinarith
  · rintro ⟨he, hbound⟩
    have hr := radius_nonneg (g := g) hw
    have hq := radius_quadratic (w := w) hg
    by_contra hnot
    have hp : 0 < (certificateRadius g w - e) * (certificateRadius g w + e - w) :=
      mul_pos (by linarith) (by linarith)
    nlinarith

theorem radius_better_than_triangle {g w : ℝ} (hg : 0 ≤ g) (hw : 0 ≤ w) :
    certificateRadius g w ≤ w + Real.sqrt (g / 2) := by
  apply (radius_le_iff hg hw).2
  have hs := Real.sq_sqrt (show 0 ≤ g / 2 by positivity)
  have hn := Real.sqrt_nonneg (g / 2)
  constructor
  · linarith
  · have := mul_nonneg hw hn
    nlinarith

/-- Valid for every realized computation, hence at every data-dependent stopping time. -/
theorem certified_distance {X I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (G : Geometry X) (P : Law X I) (hP : IsLaw P) (p : J → X) (B : Blend J)
    (π : I → J → ℝ) (hπ : IsCoupling P (blendLaw p B) π)
    (b : X) (hb : IsMean G.dist P b) (W : ℝ)
    (hW : transportCost G.dist P (blendLaw p B) π ≤ W) :
    G.dist (center G p B) b ≤ certificateRadius (gap G p B) W := by
  have hq := certificate_quadratic G P hP p B π hπ b hb
  have he := mul_le_mul_of_nonneg_left hW
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (G.nonneg (center G p B) b))
  apply quadratic_implies_radius (gap_nonneg G p B)
  linarith

theorem certified_tolerance {X I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (G : Geometry X) (P : Law X I) (hP : IsLaw P) (p : J → X) (B : Blend J)
    (π : I → J → ℝ) (hπ : IsCoupling P (blendLaw p B) π)
    (b : X) (hb : IsMean G.dist P b) (W e : ℝ)
    (hW : transportCost G.dist P (blendLaw p B) π ≤ W)
    (he : W ≤ e) (hg : gap G p B ≤ 2 * e * (e - W)) :
    G.dist (center G p B) b ≤ e := by
  have hw := le_trans (transport_nonneg G P (blendLaw p B) π hπ) hW
  exact le_trans (certified_distance G P hP p B π hπ b hb W hW)
    ((radius_le_iff (gap_nonneg G p B) hw).2 ⟨he, hg⟩)

/-- Outward enclosures may replace exact gap and transport values. -/
theorem certified_enclosure {X I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (G : Geometry X) (P : Law X I) (hP : IsLaw P) (p : J → X) (B : Blend J)
    (π : I → J → ℝ) (hπ : IsCoupling P (blendLaw p B) π)
    (b : X) (hb : IsMean G.dist P b) (U W : ℝ)
    (hU : gap G p B ≤ U) (hW : transportCost G.dist P (blendLaw p B) π ≤ W) :
    G.dist (center G p B) b ≤ certificateRadius U W := by
  have hq := certificate_quadratic G P hP p B π hπ b hb
  have he := mul_le_mul_of_nonneg_left hW
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (G.nonneg (center G p B) b))
  apply quadratic_implies_radius (le_trans (gap_nonneg G p B) hU)
  linarith

end CertifiedStopping
