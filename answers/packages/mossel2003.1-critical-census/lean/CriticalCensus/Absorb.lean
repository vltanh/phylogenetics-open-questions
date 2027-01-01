module

public import CriticalCensus.Rates
public import CriticalCensus.Decay

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem absorb_error {d b : ℕ} (hb : 2 ≤ b) {D E : ℝ} (hD : 0 < D) (hE : 0 < E) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ (π : Vec (d+1)) (xs : Level (d+1)),
      D * ((((j:ℝ)+1)^2)^(d+2) *
        (E * (1 / scale b j + imbalance π (scale b j) xs)) + 1 / (((j:ℝ)+1)^2)^2)
        ≤ C * residual b π (1 / b) j xs := by
  let k := 2 * (d+2)
  have hb' : (1 : ℝ) < b := Nat.one_lt_cast.mpr hb
  have hs : 1 < Real.sqrt b := by simpa using Real.sqrt_lt_sqrt zero_le_one hb'
  obtain ⟨T, hT, hgeo⟩ := geometric_tail (k+3) (inv_pos.mpr (zero_lt_one.trans hs))
    (inv_lt_one_of_one_lt₀ hs)
  refine ⟨D * (E*T + E + 1), by positivity, fun j π xs => ?_⟩
  let J := (j : ℝ) + 1
  let δ := imbalance π (scale b j) xs
  let e := residual b π (1 / b) j xs
  have hJ : 1 ≤ J := le_add_of_nonneg_left (Nat.cast_nonneg j)
  have hJ' := zero_lt_one.trans_le hJ
  have hδ : 0 ≤ δ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsq : (scale b j)^2 = (b : ℝ)^j := by
    rw [scale, ← pow_mul', pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hres : 1 / J^3 + J^k * δ ≤ e := by
    unfold e residual δ imbalance
    rw [hsq]
    exact le_add_of_nonneg_left (by positivity)
  have hsmall : 1 / J^3 ≤ e :=
    (le_add_of_nonneg_right (mul_nonneg (pow_nonneg hJ'.le k) hδ)).trans hres
  have hweight : J^k * δ ≤ e := (le_add_of_nonneg_left (by positivity)).trans hres
  have hscale : J^k * (1 / scale b j) ≤ T * e := by
    have h : 1 / scale b j ≤ T / J^(k+3) := by
      simpa only [scale, one_div, inv_pow] using hgeo j
    calc
      _ ≤ J^k * (T / J^(k+3)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = T * (1 / J^3) := by
        rw [pow_add, ← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero _ hJ'.ne'),
          ← mul_div_assoc, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsmall hT.le
  have htail : 1 / (J^2)^2 ≤ e := by
    rw [← pow_mul]
    exact (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ hJ (by decide : 3 ≤ 2*2))).trans hsmall
  rw [← pow_mul]
  change D * (J^k * (E * (1 / scale b j + δ)) + 1 / (J^2)^2) ≤ D * (E*T + E + 1) * e
  calc
    _ = D * (E * (J^k * (1 / scale b j) + J^k * δ) + 1 / (J^2)^2) := by ring
    _ ≤ D * (E * (T * e + e) + e) := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hscale hweight) hE.le) htail) hD.le
    _ = _ := by ring

end CriticalCensus
