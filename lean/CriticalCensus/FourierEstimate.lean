module

public import CriticalCensus.Product
public import CriticalCensus.ReplaceFactors
public import CriticalCensus.ReplaceTypes
public import CriticalCensus.GaussianRate

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem fourier_estimate {d : ℕ} {L : Frame d} {a c A : ℝ}
    {Q : Fin (d+1) → Block d} (ha : 0 < a)
    (hc : 0 < c) (hA : 0 < A) (hQ : controlled L a Q c A)
    {π : Vec (d+1)} (hπ : ∀ i, 0 < π i) (hπ' : ∑ i, π i = 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ s : ℝ, 0 < s → ∀ xs : Level (d+1), (xs.length:ℝ) = s^2 →
      ∀ t, inDomain (s*a) t →
      ‖(xs.map (fun i => phi L a (Q i) (s⁻¹ • t))).prod -
        (Real.exp (-mixedRate L a Q π t) : ℂ)‖ ≤
        D * (1/s + imbalance π s xs) * envelope c t := by
  let K := A * Real.exp (c*a^2)
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K + A, add_pos hk hA, ?_⟩
  intro s hs xs hx t ht
  let w := s⁻¹ • t
  have hw : inDomain a w := by
    unfold inDomain w
    rw [smul_smul, ← mul_inv_rev]
    exact ht
  have hfirst := replace_factors hc hA hQ xs w hw
  have bound := domain_bound ha hw
  have he : Real.exp (c * ‖w‖^2) ≤ Real.exp (c*a^2) := by gcongr
  have hnorm : ‖w‖ = ‖t‖ / s := norm_rescale hs t
  have hz : (xs.length : ℝ) * c * ‖w‖^2 = c * ‖t‖^2 := by
    rw [hx,hnorm]; field_simp
  have hu : (xs.length : ℝ) * A * ‖w‖^3 * Real.exp (c * ‖w‖^2) ≤
      K * (1/s) * ‖t‖^3 := by
    refine (mul_le_mul_of_nonneg_left he (by positivity :
      0 ≤ (xs.length : ℝ) * A * ‖w‖^3)).trans ?_
    rw [hx,hnorm]
    unfold K
    exact le_of_eq (by field_simp)
  rw [hz] at hfirst
  have hv := replace_types hc hA hQ hπ hπ' hs hx t hw
  have hd : 0 ≤ imbalance π s xs := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Real.exp (-listRate L a Q xs w) : ℂ) _).trans ?_
  refine (add_le_add (hfirst.trans (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)) hv).trans ?_
  unfold envelope
  rw [← add_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [← sub_nonneg]
  ring_nf
  positivity

end CriticalCensus
