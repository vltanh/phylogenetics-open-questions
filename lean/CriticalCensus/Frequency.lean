module

public import CriticalCensus.CellPhase

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

def normalWave {d : ℕ} (L : Frame d) (a : ℝ) (Q : Fin (d+1) → Block d)
    (π : Vec (d+1)) (v t : Vec d) : ℂ :=
  (Real.exp (-mixedRate L a Q π t) : ℂ) * wave (-dotProduct t (L v))

theorem compare_frequency {d : ℕ} {L : Frame d} {a c A : ℝ}
    {Q : Fin (d+1) → Block d} (ha : 0 < a)
    (hc : 0 < c) (hA : 0 < A) (hQ : controlled L a Q c A)
    {π : Vec (d+1)} (hπ : ∀ i, 0 < π i) (hπ' : ∑ i, π i = 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ s : ℝ, 0 < s → ∀ xs : Level (d+1), (xs.length:ℝ) = s^2 →
      ∀ x y z : Vec d, (s*a) • (z-y) ∈ shape L → ∀ t,
        ‖(window d (s*a)).indicator (blockWave L a s Q xs (y-x)) t -
          normalWave L a Q π (z-x) t‖ ≤
          D * (1/s + imbalance π s xs) * envelope c t := by
  obtain ⟨D, hD, hprod⟩ := fourier_estimate ha hc hA hQ hπ hπ'
  let K := 2 * Real.pi * d + 2
  have hK : 0 < K := by unfold K; positivity
  refine ⟨D + K / a, by positivity, ?_⟩
  intro s hs xs hlen x y z hz t
  have hδ : 0 ≤ imbalance π s xs := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hq : Real.exp (-mixedRate L a Q π t) ≤ Real.exp (-(c * ‖t‖^2)) :=
    Real.exp_le_exp.mpr (neg_le_neg (rate_lower ha hQ hπ hπ' t))
  have hnorm : ‖t‖ ≤ 1 + ‖t‖^2 + ‖t‖^3 := by
    nlinarith only [sq_nonneg (‖t‖ - 1), sq_nonneg ‖t‖, pow_nonneg (norm_nonneg t) 3]
  have hphase {r B : ℝ} (hr : r ≤ B * ‖t‖ / (s*a)) (hB : B ≤ K) :
      ‖(Real.exp (-mixedRate L a Q π t) : ℂ)‖ * r ≤
        K / a * (1/s + imbalance π s xs) * envelope c t := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hr' : r ≤ K * ‖t‖ / (s*a) := hr.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB (norm_nonneg t)) (mul_pos hs ha).le)
    calc
      _ ≤ Real.exp (-(c * ‖t‖^2)) * (K * ‖t‖ / (s*a)) :=
        (mul_le_mul_of_nonneg_left hr' (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonneg_right hq (by positivity))
      _ = K / a * (1/s) * (‖t‖ * Real.exp (-(c * ‖t‖^2))) := by ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ) (by positivity))
        (mul_le_mul_of_nonneg_right hnorm (Real.exp_pos _).le) (by positivity) (by positivity)
  rw [add_mul, add_mul]
  by_cases ht : t ∈ window d (s*a)
  · rw [Set.indicator_of_mem ht]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (normalWave L a Q π (y-x) t) _).trans
      (add_le_add ?_ ?_)
    · rw [blockWave, normalWave, ← sub_mul, norm_mul, wave_norm, mul_one]
      exact hprod s hs xs hlen t ht
    · rw [normalWave, normalWave, ← mul_sub, norm_mul]
      exact hphase (cell_phase (mul_pos hs ha) hz x t) (le_add_of_nonneg_right zero_le_two)
  · rw [Set.indicator_of_notMem ht, zero_sub, norm_neg, normalWave, norm_mul, wave_norm]
    refine (hphase (outside_window (mul_pos hs ha) ht)
      (le_add_of_nonneg_left (by positivity))).trans (le_add_of_nonneg_left ?_)
    unfold envelope
    positivity

end CriticalCensus
