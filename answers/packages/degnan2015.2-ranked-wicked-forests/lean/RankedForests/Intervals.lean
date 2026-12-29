module

public import RankedForests.Defs
public import RankedForests.Main

@[expose] public section
namespace RankedForests

theorem linear_margin (x : ℕ → ℝ) :
    180 * margin x = x 0 * slope (x 1) (x 2) - thresholdNumerator (x 1) (x 2) := by
  norm_num [margin, peval, selfPoly, crossPoly, m3, monomial, slope, curvature, thresholdNumerator]
  ring

private theorem curve_nonpos {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    curvature z ≤ 0 := by
  have hb : z ^ 2 ≤ 1 := by nlinarith
  unfold curvature
  nlinarith [mul_self_le_mul_self (sq_nonneg z) hb]

theorem slope_bounds (y z : ℝ) (hy : 0 < y) (hy' : y < 1)
    (hz : 0 < z) (hz' : z < 1) :
    0 < slope y z ∧ slope y z ≤ 90 := by
  have h := curve_nonpos hz hz'
  have hy2 : y^2 ≤ 1 := by nlinarith
  have hz2 : z^2 ≤ 1 := by nlinarith
  have hu := mul_nonneg (sub_nonneg.mpr hy2) (neg_nonneg.mpr h)
  unfold slope
  constructor
  · unfold curvature at *
    nlinarith [mul_nonneg (sub_nonneg.mpr hy'.le) (sq_nonneg z), sq_nonneg (z^2)]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) h,
      mul_nonneg hy.le (sq_nonneg z)]

theorem earliest_interval (x : ℕ → ℝ) (hx : ValidParameters 5 x) :
    0 < margin x ↔ thresholdNumerator (x 1) (x 2) / slope (x 1) (x 2) < x 0 := by
  rw [div_lt_iff₀ (slope_bounds _ _ (hx 1).1 (hx 1).2 (hx 2).1 (hx 2).2).1]
  constructor <;> intro h <;> linarith [linear_margin x]

private theorem middle_lower {y z : ℝ} (hy : y < 1)
    (hz : 0 < z) (hz' : z < 1) (h : 2*z^2 + 2*z - 3 ≤ 0) :
    0 ≤ (1+y) * curvature z - 50*z^2 - 10*z^3 - 60*z + 120 := by
  have hz5 : z ≤ 5 / 6 := by nlinarith
  have h2 : z^2 ≤ (5 / 6 : ℝ)^2 := by gcongr
  have h3 : z^3 ≤ (5 / 6 : ℝ)^3 := by gcongr
  have hr : 0 ≤ 30 - 10*z - 10*z^2 - 20*z^3 := by linarith
  have h0 := mul_nonneg (sub_nonneg.mpr hz'.le) hr
  have h1 := mul_nonneg (sub_nonneg.mpr hy.le) (neg_nonneg.mpr (curve_nonpos hz hz'))
  unfold curvature at *
  linarith

theorem boundary_loss (x : ℕ → ℝ) :
    180 * (boundary (x 2) - margin x) =
      (1 - x 0) * slope (x 1) (x 2) + (1 - x 1) *
       ((1 + x 1) * curvature (x 2) - 50*(x 2)^2 - 10*(x 2)^3 - 60*(x 2) + 120) := by
  rw [mul_sub, linear_margin]
  unfold boundary slope curvature thresholdNumerator
  ring

theorem terminal_necessary (x : ℕ → ℝ) (hx : ValidParameters 5 x) (h : 0 < margin x) :
    0 < 2*(x 2)^2 + 2*x 2 - 3 := by
  by_contra! ha
  have hu := (slope_bounds _ _ (hx 1).1 (hx 1).2 (hx 2).1 (hx 2).2).1
  have hv := middle_lower (hx 1).2 (hx 2).1 (hx 2).2 ha
  have hd : 0 < boundary (x 2) := by
    linarith [boundary_loss x, mul_pos (sub_pos.mpr (hx 0).2) hu,
      mul_nonneg (sub_nonneg.mpr (hx 1).2.le) hv]
  unfold boundary at hd
  linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (x 2 - 1)) ha]

theorem terminal_sufficient (z : ℝ) (hz : 0 < z) (hz' : z < 1)
    (h : 0 < 2*z^2 + 2*z - 3) :
    ∃ x : ℕ → ℝ, ValidParameters 5 x ∧ x 2 = z ∧ 0 < margin x := by
  have hd : 0 < boundary z := by
    unfold boundary
    exact div_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hz'.ne)) h) (by norm_num)
  have hd1 : boundary z ≤ 1 := by
    have hz2 : (z - 1)^2 ≤ 1 := by nlinarith
    have hx : 2*z^2 + 2*z - 3 ≤ 1 := by nlinarith
    unfold boundary
    nlinarith [mul_le_mul hz2 hx h.le zero_le_one]
  let t := 1 - boundary z / 4
  have ht : 0 < t ∧ t < 1 := by unfold t; constructor <;> linarith
  let x (i : ℕ) := if i = 2 then z else t
  refine ⟨x, ?_, rfl, ?_⟩
  · intro i
    unfold x
    split
    · exact ⟨hz,hz'⟩
    · exact ht
  have hi := boundary_loss x
  change 180 * (boundary z - margin x) =
      (1 - t) * slope t z + (1 - t) *
       ((1 + t) * curvature z - 50*z^2 - 10*z^3 - 60*z + 120) at hi
  have hb : (1 + t) * curvature z - 50*z^2 - 10*z^3 - 60*z + 120 ≤ 120 := by
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 + t by linarith [ht.1])
      (curve_nonpos hz hz'), sq_nonneg z, pow_nonneg hz.le 3]
  have h1 := mul_le_mul_of_nonneg_left (slope_bounds t z ht.1 ht.2 hz hz').2
    (sub_nonneg.mpr ht.2.le)
  have h2 := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht.2.le)
  have he : 1 - t = boundary z / 4 := by unfold t; ring
  linarith

theorem terminal_projection (z : ℝ) (hz : 0 < z) (hz' : z < 1) :
    (∃ x, ValidParameters 5 x ∧ x 2 = z ∧ WickedPair 5 leftTree rightTree x x) ↔
       0 < 2*z^2 + 2*z - 3 := by
  constructor
  · rintro ⟨x,hx,rfl,hw⟩
    exact terminal_necessary x hx ((pair_region _ _ hx hx).mp hw).1
  · intro h
    obtain ⟨x,hx,hz2,hm⟩ := terminal_sufficient z hz hz' h
    exact ⟨x,hx,hz2,(pair_region _ _ hx hx).mpr ⟨hm,hm⟩⟩

end RankedForests
