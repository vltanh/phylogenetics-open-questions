import CastlesBias.Inconsistency

namespace CastlesBias
open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
noncomputable section

theorem scaled_valid {p : Parameters} (hp : Valid p) {rateScale : ℝ} (hScale : 0 < rateScale) :
    Valid (scaledRates p rateScale) := by
  rcases hp with ⟨hs, ht, ha, hb, hc, hla, hlb, hlc, hld⟩
  exact ⟨hs, ht, mul_pos hScale ha, mul_pos hScale hb, hc, hla, hlb, hlc, hld⟩

theorem ray_basic_positive {p : Parameters} (hp : Valid p) :
    0 < rayJ p ∧ 0 < rayK p ∧ 0 < rayR p := by
  have hJ := internal_pos hp
  have hK : 0 < rayK p :=
    add_pos (mul_pos hp.2.2.1 (H_pos hp.1))
      (mul_pos hp.2.2.2.1 (H_pos hp.2.1))
  have hR : 0 < rayR p :=
    mul_pos (sub_pos.mpr (survival_bounds hp.1).2)
      (sub_pos.mpr (survival_bounds hp.2.1).2)
  exact ⟨hJ, hK, hR⟩

theorem directional_deficit_pos {p : Parameters} (hp : Valid p) :
    0 < D p * rayJ p - 3 * rayK p := by
  have hx := survival_bounds hp.1
  have hy := survival_bounds hp.2.1
  have hqx : p.s * q p < 1 - x p := by
    have h := mul_lt_mul_of_pos_left hy.2 (mul_pos hp.1 hx.1)
    have ht := survival_tangent hp.1
    dsimp [q, x, y]
    nlinarith
  have hqy : p.t * q p < 1 - y p := by
    have h := mul_lt_mul_of_pos_left hx.2 (mul_pos hp.2.1 hy.1)
    have ht := survival_tangent hp.2.1
    dsimp [q, x, y]
    nlinarith
  have hq := (q_bounds hp).1
  have hsx : 0 < 3 * (1 - x p) - 2 * q p * p.s := by
    nlinarith [mul_pos hq hp.1]
  have hty : 0 < 3 * (1 - y p) - 2 * q p * p.t := by
    nlinarith [mul_pos hq hp.2.1]
  have he : D p * rayJ p - 3 * rayK p =
      p.a * (3 * (1 - x p) - 2 * q p * p.s) +
      p.b * (3 * (1 - y p) - 2 * q p * p.t) := by
    dsimp [D, rayJ, rayK, trueInternal, H, x, y]
    ring
  rw [he]
  exact add_pos (mul_pos hp.2.2.1 hsx) (mul_pos hp.2.2.2.1 hty)

theorem ray_coefficients_positive {p : Parameters} (hp : Valid p) :
    0 < rayA p ∧ 0 < rayB p ∧ 0 < rayC p := by
  rcases ray_basic_positive hp with ⟨hJ, hK, hR⟩
  have hc := hp.2.2.2.2.1
  dsimp [rayA, rayB, rayC]
  exact ⟨mul_pos hJ (directional_deficit_pos hp), by positivity, by positivity⟩

theorem ray_polynomial (p : Parameters) (rateScale : ℝ) :
    biasPolynomial (scaledRates p rateScale) = -rayA p * rateScale ^ 2 + rayB p * rateScale + rayC p := by
  dsimp [biasPolynomial, scaledRates, U, D, trueInternal, rayA, rayB, rayC,
    rayJ, rayK, rayR, q, x, y]
  ring

theorem positive_root_laws {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    0 < positiveRoot A B C ∧
    A * positiveRoot A B C ^ 2 - B * positiveRoot A B C - C = 0 ∧
    0 < A * positiveRoot A B C - B := by
  let r := positiveRoot A B C
  have hdisc : 0 ≤ B ^ 2 + 4 * A * C := by positivity
  have hs := Real.sq_sqrt hdisc
  have hs0 := Real.sqrt_nonneg (B ^ 2 + 4 * A * C)
  have hsB : B < Real.sqrt (B ^ 2 + 4 * A * C) := by
    nlinarith [mul_pos hA hC]
  have hlin : 2 * A * r - B = Real.sqrt (B ^ 2 + 4 * A * C) := by
    dsimp [r, positiveRoot]
    field_simp [ne_of_gt hA]
    ring
  have hsq : (2 * A * r - B) ^ 2 = B ^ 2 + 4 * A * C := by
    rw [hlin]
    exact hs
  have hmul : A * (A * r ^ 2 - B * r - C) = 0 := by nlinarith [hsq]
  have hroot : A * r ^ 2 - B * r - C = 0 :=
    (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hA)
  have hr : 0 < r := by dsimp [r, positiveRoot]; positivity
  exact ⟨hr, hroot, by change 0 < A * r - B; linarith⟩

theorem quadratic_signs {A B C rateScale : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hScale : 0 < rateScale) :
    (0 < -A * rateScale ^ 2 + B * rateScale + C ↔ rateScale < positiveRoot A B C) ∧
    (-A * rateScale ^ 2 + B * rateScale + C = 0 ↔ rateScale = positiveRoot A B C) ∧
    (-A * rateScale ^ 2 + B * rateScale + C < 0 ↔ positiveRoot A B C < rateScale) := by
  let r := positiveRoot A B C
  rcases positive_root_laws hA hB hC with ⟨hr, hroot, hcoef⟩
  have hf : -A * rateScale ^ 2 + B * rateScale + C = (r - rateScale) * (A * (r + rateScale) - B) := by
    change A * r ^ 2 - B * r - C = 0 at hroot
    linear_combination -hroot
  have hc : 0 < A * (r + rateScale) - B := by
    change 0 < A * r - B at hcoef
    nlinarith [mul_pos hA hScale]
  constructor
  · rw [hf, mul_pos_iff_of_pos_right hc, sub_pos]
  constructor
  · rw [hf, mul_eq_zero, or_iff_left (ne_of_gt hc), sub_eq_zero]
    exact eq_comm
  · have hn : -A * rateScale ^ 2 + B * rateScale + C < 0 ↔ 0 < -(-A * rateScale ^ 2 + B * rateScale + C) := neg_pos.symm
    rw [hn, hf, ← neg_mul, mul_pos_iff_of_pos_right hc]
    change 0 < -(r - rateScale) ↔ r < rateScale
    constructor <;> intro h <;> linarith

theorem exact_rate_threshold {p : Parameters} (hp : Valid p) {rateScale : ℝ} (hScale : 0 < rateScale) :
    0 < threshold p ∧
    (trueInternal (scaledRates p rateScale) < populationInternal (scaledRates p rateScale) ↔ rateScale < threshold p) ∧
    (populationInternal (scaledRates p rateScale) = trueInternal (scaledRates p rateScale) ↔ rateScale = threshold p) ∧
    (populationInternal (scaledRates p rateScale) < trueInternal (scaledRates p rateScale) ↔ threshold p < rateScale) := by
  rcases ray_coefficients_positive hp with ⟨hA, hB, hC⟩
  rcases internal_bias_classification (scaled_valid hp hScale) with ⟨ho, he, hu⟩
  rw [ray_polynomial] at ho he hu
  rcases quadratic_signs hA hB hC hScale with ⟨qo, qe, qu⟩
  exact ⟨(positive_root_laws hA hB hC).1, ho.trans qo, he.trans qe, hu.trans qu⟩

theorem ray_estimate_envelope {p : Parameters} (hp : Valid p) {rateScale : ℝ} (hScale : 0 < rateScale) :
    3 * (rateScale * rayK p + p.c * rayR p) / D p < populationInternal (scaledRates p rateScale) ∧
    populationInternal (scaledRates p rateScale) <
      3 * (rateScale * rayK p + p.c * rayR p) / D p + p.c / 3 := by
  have hs := scaled_valid hp hScale
  have hb := taylor_bounds hs.2.2.2.2.1 (delta_pos hs)
  have he : deltaInner (scaledRates p rateScale) = 3 * (rateScale * rayK p + p.c * rayR p) / D p := by
    dsimp [deltaInner, U, scaledRates, rayK, rayR, D, q, x, y]
    ring
  change deltaInner (scaledRates p rateScale) < populationInternal (scaledRates p rateScale) ∧
    populationInternal (scaledRates p rateScale) < deltaInner (scaledRates p rateScale) + p.c / 3 at hb
  simpa only [he] using hb

end
end CastlesBias
