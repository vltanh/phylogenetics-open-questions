module

public import CriticalCensus.Frequency
public import CriticalCensus.IntegralError
public import CriticalCensus.InverseNormal
public import CriticalCensus.Basis

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

private theorem divide_cell_volume {v p q K D e J : ℝ} (hv : 0 < v) (hD : 0 < D)
    (he : 0 ≤ e) (h : |v * p - K * q| ≤ D * e * J) :
    |p - K / v * q| ≤ D * (|J| + 1) / v * e := by
  have heq : v * p - K * q = v * (p - K / v * q) := by
    rw [mul_sub, ← mul_assoc v, mul_div_cancel₀ _ hv.ne']
  rw [heq, abs_mul, abs_of_pos hv] at h
  apply (mul_le_mul_iff_right₀ hv).mp
  rw [← mul_assoc v, mul_div_cancel₀ _ hv.ne', mul_right_comm D]
  exact h.trans (mul_le_mul_of_nonneg_left
    ((le_abs_self J).trans (le_add_of_nonneg_right zero_le_one)) (mul_nonneg hD.le he))

theorem pointwise_estimate {d b H h : ℕ} {F : Family d} {π : Vec (d+1)}
    {A V : ℕ → Channel d} {L : Frame d} {S : Set (Fin d → ℤ)}
    (hd : 0 < d) (hb : 2 ≤ b) (hp : independent F b H) (hm : momentsMatch F b H π A V)
    (hπ : ∀ i, 0 < π i) (hπ' : ∑ i, π i = 1) (hh : H ≤ h) (hh' : h ≤ 2*H)
    (hg : gridded F H L) (hl : latticeFrame S L) (hz : 0 ∈ S)
    (hs : ∀ i, ∀ v ∈ S, ∃ y, occurs F h i y ∧ v = projected y) :
    ∃ K D : ℝ, 0 < K ∧ 0 < D ∧ ∀ j, ∀ xs : Level (d+1), xs.length = b^j →
    let μ := (A h).mulVec (centered b π j xs)
    let p := blend F (spread L b π) j h xs
    ∀ z, |p z - K * density (V h) (z-μ)| ≤
      D * (1/scale b j + imbalance π (scale b j) xs) := by
  choose Q hQ using fun i : Fin (d+1) => finite_representation hp hh [i]
  have hsQ : ∀ i, ∀ v ∈ S, ∃ y ∈ (Q i).support, v = projected y := by
    intro i v hv
    obtain ⟨y, hy, hproj⟩ := hs i v hv
    exact ⟨y, (occurrence_iff (hQ i) y).mp hy, hproj⟩
  have ha := scale_pos hb h
  obtain ⟨c, B, hc, hB, hctrl⟩ := uniform_control hd ha hl hz hsQ
  obtain ⟨D, hD, hfreq⟩ := compare_frequency ha hc hB hctrl hπ hπ'
  obtain ⟨K, hK, hnormal⟩ := inverse_normal hd hh hh' hm hQ L
  have hv := (cell_geometry L).2.2.1
  let J := ∫ t : Vec d, envelope c t
  refine ⟨K / volume.real (shape L), D * (|J| + 1) / volume.real (shape L),
    div_pos hK hv, by positivity, ?_⟩
  intro j xs hx μ p z
  have hj := scale_pos hb j
  have hlen : (xs.length : ℝ) = scale b j ^ 2 := by
    rw [hx, Nat.cast_pow, scale, pow_right_comm, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hscale : scale b (j+h) = scale b j * scale b h := pow_add _ _ _
  obtain ⟨y, hy, hdiscrete⟩ := inverse_discrete hb hp hm hh hh' hx hQ hg z
  rw [hscale] at hy hdiscrete
  obtain ⟨hf, hef⟩ := hdiscrete
  obtain ⟨hg', heg⟩ := hnormal (z-μ)
  have herr := integrated_error hd hc hf hg' (hfreq _ hj xs hlen μ y z hy)
  rw [hef, heg, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at herr
  exact divide_cell_volume hv hD (add_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)) herr

end CriticalCensus
