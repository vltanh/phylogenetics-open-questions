module

public import CriticalCensus.Energy

@[expose] public noncomputable section

namespace CriticalCensus

theorem observation_bound {d H : ℕ} {B W : Channel d} (hd : 0 < d)
    (hw : ∀ v, 0 ≤ form W v) (hp : ∀ v, energy B W H v = 0 → v = 0) :
    observed B W H := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hc : Continuous (energy B W H) := by
    rw [funext (energy_identity B W H)]
    exact continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : Vec d) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
  have hu' : u ≠ 0 := norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hu).trans_ne one_ne_zero)
  have hpos : 0 < energy B W H u :=
    lt_of_le_of_ne' (Finset.sum_nonneg fun _ _ => hw _) fun h => hu' (hp u h)
  refine ⟨hw, (energy B W H u)⁻¹, inv_pos.mpr hpos, ?_⟩
  intro v
  by_cases hv : v = 0
  · simp [hv, energy_identity, form]
  have hunit : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Vec d) 1 :=
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hv)
  have hscale : energy B W H (‖v‖⁻¹ • v) = (‖v‖ ^ 2)⁻¹ * energy B W H v := by
    rw [energy_identity, energy_identity, ← inv_pow]
    simp only [form, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      sq, mul_assoc]
  have h : energy B W H u ≤ energy B W H (‖v‖⁻¹ • v) := hmin hunit
  rw [hscale, le_inv_mul_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hv))] at h
  rwa [le_inv_mul_iff₀ hpos, mul_comm]

end CriticalCensus
