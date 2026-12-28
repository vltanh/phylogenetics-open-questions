module

public import RateThreshold.Model

@[expose] public section

set_option autoImplicit false

namespace RateThreshold

theorem positive_quartic {z : ℝ} (hz : 0 < z) :
    0 < 4*z^4 + z^3 - 2*z + 1 := by
  by_cases h : z ≤ 1/2
  · have h₁ : 0 ≤ 1-2*z := by linarith
    have h₂ : 0 < z^3 := pow_pos hz 3
    nlinarith [sq_nonneg (z^2)]
  · have h₁ : 0 ≤ z-1/2 := by linarith
    have hid : 4*z^4 + z^3 - 2*z + 1 =
        4*(z-1/2)^4 + 9*(z-1/2)^3 + (15/2)*(z-1/2)^2 +
          (3/4)*(z-1/2) + 3/8 := by ring
    rw [hid]
    positivity

theorem true_endpoint_gap {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    0 < trueWeight (z^3) z - pendantWeight (z^3) z / 3 := by
  have h₁ : 0 < 1-z := sub_pos.mpr hz'
  have hid : trueWeight (z^3) z - pendantWeight (z^3) z / 3 =
      z^6*(1-z)^2*(5 + 6*z + 7*z^2 + 8*z^3 + z^4 + 2*z^4*(1-z))/16 := by
    unfold trueWeight pendantWeight
    ring
  rw [hid]
  positivity

theorem false_endpoint_gap {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    0 < pendantWeight (z^3) z / 3 - falseWeight (z^3) z := by
  have hx : z^3 < 1 := pow_lt_one₀ (le_of_lt hz) hz' (by norm_num)
  have h₁ : 0 < 1-z^3 := sub_pos.mpr hx
  have h₂ := positive_quartic hz
  have hid : pendantWeight (z^3) z / 3 - falseWeight (z^3) z =
      z^6*(1-z^3)*(4*z^4+z^3-2*z+1)/16 := by
    unfold pendantWeight falseWeight
    ring
  rw [hid]
  positivity

theorem separation {z y : ℝ} (hz : 0 < z) (hz' : z < 1)
    (hy : 0 ≤ y) (hy' : y ≤ z) :
    falseWeight (z^3) y < pendantWeight (z^3) y / 3 ∧
      pendantWeight (z^3) y / 3 < trueWeight (z^3) y := by
  have hx : 0 < z^3 := pow_pos hz 3
  have hx' : z^3 < 1 := pow_lt_one₀ (le_of_lt hz) hz' (by norm_num)
  have hxgap : 0 < 1-z^3 := sub_pos.mpr hx'
  have htrue := true_endpoint_gap hz hz'
  have hfalse := false_endpoint_gap hz hz'
  have hfalse₀ : 0 < pendantWeight (z^3) 0 / 3 - falseWeight (z^3) 0 := by
    have hid : pendantWeight (z^3) 0 / 3 - falseWeight (z^3) 0 =
        (z^3)^2*(1-z^3)*(z^3+1)/16 := by
      unfold pendantWeight falseWeight
      ring
    rw [hid]
    positivity
  have hext : trueWeight (z^3) y - pendantWeight (z^3) y / 3 =
      trueWeight (z^3) z - pendantWeight (z^3) z / 3 +
        (z-y)*(z^3)^2*(z^3+1)*(z^3+2)/8 := by
    unfold trueWeight pendantWeight
    ring
  have hnon : 0 ≤ (z-y)*(z^3)^2*(z^3+1)*(z^3+2)/8 := by
    have : 0 ≤ z-y := sub_nonneg.mpr hy'
    positivity
  have hinterp : z * (pendantWeight (z^3) y / 3 - falseWeight (z^3) y) =
      (z-y) * (pendantWeight (z^3) 0 / 3 - falseWeight (z^3) 0) +
        y * (pendantWeight (z^3) z / 3 - falseWeight (z^3) z) := by
    unfold pendantWeight falseWeight
    ring
  have hgap : 0 < pendantWeight (z^3) y / 3 - falseWeight (z^3) y := by
    rcases lt_or_eq_of_le hy with hypos | hyzero
    · have h₁ : 0 ≤ (z-y) *
          (pendantWeight (z^3) 0 / 3 - falseWeight (z^3) 0) :=
        mul_nonneg (sub_nonneg.mpr hy') (le_of_lt hfalse₀)
      have h₂ := mul_pos hypos hfalse
      have hprod : 0 < z * (pendantWeight (z^3) y / 3 - falseWeight (z^3) y) := by
        linarith
      exact pos_of_mul_pos_right hprod hz.le
    · subst y
      exact hfalse₀
  constructor <;> linarith

theorem separation_correct {z y : ℝ} (hz : 0 < z) (hz' : z < 1)
    (hy : 0 ≤ y) (hy' : y ≤ z) :
    Correct (trueWeight (z^3) y) (falseWeight (z^3) y)
      (pendantWeight (z^3) y) (1/3) := by
  obtain ⟨hf,hp⟩ := separation hz hz' hy hy'
  constructor <;> linarith

end RateThreshold
