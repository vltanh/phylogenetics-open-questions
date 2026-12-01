import GreedyTrace.Base

namespace GreedyTrace

/- The next lemma is the elementary one-dimensional concavity argument,
   written as an exact polynomial identity over the integers. -/
lemma quadratic_endpoints (a b c B x : ℤ) (ha : 0 < a)
    (hx : 0 ≤ x) (hxa : x ≤ a)
    (h0 : B ≤ c) (h1 : B ≤ -a ^ 2 + b * a + c) :
    B ≤ -x ^ 2 + b * x + c := by
  have hleft : 0 ≤ (a - x) * (c - B) := mul_nonneg (by omega) (by omega)
  have hright : 0 ≤ x * (-a ^ 2 + b * a + c - B) := mul_nonneg hx (by omega)
  have hcurvature : 0 ≤ a * x * (a - x) :=
    mul_nonneg (mul_nonneg ha.le hx) (sub_nonneg.mpr hxa)
  have hid : a * (-x ^ 2 + b * x + c - B) =
      (a - x) * (c - B) + x * (-a ^ 2 + b * a + c - B) + a * x * (a - x) := by
    ring
  have hmul : 0 ≤ a * (-x ^ 2 + b * x + c - B) := by
    rw [hid]
    linarith
  by_contra hlt
  have hneg : -x ^ 2 + b * x + c - B < 0 := by omega
  have hproduct := mul_neg_of_pos_of_neg ha hneg
  exact (not_lt_of_ge hmul) hproduct

theorem rectangle_cut_bound (p q s t : ℤ)
    (hp : 5 ≤ p) (hq : 5 ≤ q) (hpq : p ≤ q + 1) (hqp : q ≤ p + 1)
    (hs : 0 ≤ s) (hsp : s ≤ p) (ht : 0 ≤ t) (htq : t ≤ q) :
    p + q + 3 < (s + t) * (p + q - s - t) + 3 * (p - s + t) := by
  have h00 : p + q + 4 ≤ 3 * p := by omega
  have h11 : p + q + 4 ≤ 3 * q := by omega
  have hpq' : p + q + 4 ≤ p * q := by
    have hprod := mul_nonneg (show 0 ≤ p - 2 by omega) (show 0 ≤ q - 2 by omega)
    nlinarith
  have h01 : p + q + 4 ≤ p * q + 3 * p + 3 * q := by nlinarith
  have hzero : p + q + 4 ≤ t * (p + q - t) + 3 * (p + t) := by
    have h := quadratic_endpoints q (p + q + 3) (3 * p) (p + q + 4) t
      (by omega) ht htq h00 (by nlinarith [h01])
    convert h using 1 <;> ring
  have hfull : p + q + 4 ≤ (p + t) * (q - t) + 3 * t := by
    have h := quadratic_endpoints q (q - p + 3) (p * q) (p + q + 4) t
      (by omega) ht htq hpq' (by nlinarith [h11])
    convert h using 1 <;> ring
  have h := quadratic_endpoints p (p + q - 2 * t - 3)
    (t * (p + q - t) + 3 * (p + t)) (p + q + 4) s
    (by omega) hs hsp hzero (by nlinarith [hfull])
  nlinarith

theorem no_y_cut_bound (r c : ℤ) (hc : 2 ≤ c) (hcr : c ≤ r) :
    r + 3 < c * (r - c) + 3 * c := by
  have hprod : 0 ≤ (c - 1) * (r - c) := mul_nonneg (by omega) (by omega)
  nlinarith

end GreedyTrace
