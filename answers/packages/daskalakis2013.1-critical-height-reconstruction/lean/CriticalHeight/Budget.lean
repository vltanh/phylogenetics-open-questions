import CriticalHeight.Main

noncomputable section

namespace CriticalHeight

theorem four_term_budget (n B L D H R C s δ : ℝ)
    (hB : 0 < B) (hL : 0 < L) (hH : 0 < H) (hR : 0 < R) (hs : 0 < s)
    (h0 : 12 * n * D ≤ δ * B * L)
    (h1 : 2048 * n ^ 2 * B ^ 2 * L * D ≤ δ * H ^ 2)
    (h2 : 4 * n ^ 2 * B * L ≤ δ * R ^ 2)
    (h3 : 4 * C * n ^ 2 ≤ δ * B * s ^ 2) :
    finiteRisk n B L D H R C s ≤ δ := by
  have h0' : 3 * n * D / (B * L) ≤ δ / 4 := by
    apply (div_le_iff₀ (mul_pos hB hL)).2
    nlinarith
  have h1' : 512 * n ^ 2 * B ^ 2 * L * D / H ^ 2 ≤ δ / 4 := by
    apply (div_le_iff₀ (sq_pos_of_pos hH)).2
    nlinarith
  have h2' : n ^ 2 * B * L / R ^ 2 ≤ δ / 4 := by
    apply (div_le_iff₀ (sq_pos_of_pos hR)).2
    nlinarith
  have h3' : C * n ^ 2 / (B * s ^ 2) ≤ δ / 4 := by
    apply (div_le_iff₀ (mul_pos hB (sq_pos_of_pos hs))).2
    nlinarith
  unfold finiteRisk
  linarith

theorem floor_radius (ε L : ℝ) (hsize : 32 ≤ ε * L) :
    ε * L / 32 ≤ (⌊ε * L / 16⌋ : ℤ) ∧
    ((⌊ε * L / 16⌋ : ℤ) : ℝ) ≤ ε * L / 16 := by
  have hlo := Int.lt_floor_add_one (ε * L / 16)
  have hhi := Int.floor_le (ε * L / 16)
  constructor
  · linarith
  · exact hhi

theorem bias_budget (ε L H R : ℝ) (hL : 0 < L)
    (hH : H ≤ ε * L / 16) (hR : R = ε * L / 8) :
    bias L H R + ε / 2 ≤ 3 * ε / 4 := by
  have hnum : 2 * H + R ≤ (ε / 4) * L := by rw [hR]; nlinarith
  have hdiv : bias L H R ≤ ε / 4 := (div_le_iff₀ hL).2 hnum
  linarith

theorem design_budget (n B L D H C ε δ : ℝ)
    (hn : 1 ≤ n) (hB : 1 ≤ B) (hD : 1 ≤ D) (hC : 3 ≤ C)
    (hL : 0 < L) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hBlo : 16 * C * n ^ 2 ≤ δ * ε ^ 2 * B)
    (hLlo : 2097152 * n ^ 2 * B ^ 2 * D ≤ δ * ε ^ 2 * L)
    (hHlo : ε * L / 32 ≤ H) (hHhi : H ≤ ε * L / 16) :
    finiteRisk n B L D H (ε * L / 8) C (ε / 2) ≤ δ := by
  have hn0 : 0 ≤ n := by linarith
  have hB0 : 0 < B := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hH0 : 0 < H := lt_of_lt_of_le (by positivity) hHlo
  have hεsq : ε ^ 2 ≤ 1 := by nlinarith
  have hδL : 0 ≤ δ * L := by positivity
  have hdrop : δ * ε ^ 2 * L ≤ δ * L := by
    nlinarith [mul_nonneg hδL (sub_nonneg.mpr hεsq)]
  have hLstrong : 2097152 * n ^ 2 * B ^ 2 * D ≤ δ * L := hLlo.trans hdrop
  have hn2 : n ≤ n ^ 2 := by nlinarith
  have hB2 : 1 ≤ B ^ 2 := by nlinarith
  have hnB : n ≤ n ^ 2 * B ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg n) (sub_nonneg.mpr hB2)]
  have hnd : n * D ≤ n ^ 2 * B ^ 2 * D :=
    mul_le_mul_of_nonneg_right hnB hD0
  have hδBL : δ * L ≤ δ * B * L := by
    nlinarith [mul_nonneg hδL (sub_nonneg.mpr hB)]
  have h0 : 12 * n * D ≤ δ * B * L := by
    nlinarith [mul_nonneg hn0 hD0]
  have hLtimes : 2097152 * n ^ 2 * B ^ 2 * L * D ≤ δ * ε ^ 2 * L ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hLlo (le_of_lt hL)]
  have hHsq : ε ^ 2 * L ^ 2 ≤ 1024 * H ^ 2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hHlo)
      (by positivity : 0 ≤ H + ε * L / 32)
    nlinarith
  have hHδ := mul_le_mul_of_nonneg_left hHsq (le_of_lt hδ)
  have h1 : 2048 * n ^ 2 * B ^ 2 * L * D ≤ δ * H ^ 2 := by nlinarith
  have hBD : 1 ≤ B * D := by nlinarith [mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hD)]
  have hbase : 0 ≤ n ^ 2 * B * L := by positivity
  have hprod : n ^ 2 * B * L ≤ n ^ 2 * B ^ 2 * L * D := by
    nlinarith [mul_nonneg hbase (sub_nonneg.mpr hBD)]
  have h2 : 4 * n ^ 2 * B * L ≤ δ * (ε * L / 8) ^ 2 := by nlinarith
  have h3 : 4 * C * n ^ 2 ≤ δ * B * (ε / 2) ^ 2 := by nlinarith
  exact four_term_budget n B L D H (ε * L / 8) C (ε / 2) δ
    hB0 hL hH0 (by positivity) (by positivity) h0 h1 h2 h3

end CriticalHeight
