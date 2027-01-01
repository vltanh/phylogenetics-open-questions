module

public import CriticalCensus.TileIntegral

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem tile_balanced {d : ℕ} (L : Frame d) {s : ℝ} (hs : 0 < s) (x : Vec d) :
    balanced (tile L s x) x ∧ Measurable (tile L s x) := by
  obtain ⟨hm, _, hv, hlin⟩ := cell_geometry L
  refine ⟨⟨fun z => ?_, ?_, ?_, fun u => ?_⟩, ?_⟩
  · exact mul_nonneg (div_nonneg (pow_nonneg hs.le _) hv.le)
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  · simpa only [one_mul] using tile_integrable L hs x (f := fun _ => 1) continuous_const
  · simpa only [one_mul, setIntegral_const, smul_eq_mul, mul_one, div_self hv.ne'] using
      tile_integral L hs x (fun _ => 1)
  · have hu : Continuous (fun z => dotProduct u (z-x)) :=
      continuous_const.dotProduct (continuous_id.sub continuous_const)
    refine ⟨tile_integrable L hs x hu, ?_⟩
    rw [tile_integral L hs]
    simp only [add_sub_cancel_right, dotProduct_smul, smul_eq_mul, integral_const_mul,
      hlin, mul_zero, zero_div]
  · have he : Measurable (fun z => s • (z-x)) := by fun_prop
    exact measurable_const.mul ((measurable_const.indicator hm).comp he)

theorem tile_moment {d : ℕ} (L : Frame d) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → ∀ x : Vec d,
      Integrable (fun z => ‖z-x‖^k * tile L s x z) ∧
      (∫ z, ‖z-x‖^k * tile L s x z) ≤ C / s^k := by
  let m := (∫ u in shape L, ‖u‖^k) / volume.real (shape L)
  refine ⟨|m| + 1, by positivity, fun s hs x => ⟨tile_integrable L hs x (by fun_prop), ?_⟩⟩
  rw [tile_integral L hs]
  simp only [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
    mul_pow, inv_pow, integral_const_mul]
  rw [mul_div_assoc, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right ((le_abs_self m).trans (le_add_of_nonneg_right zero_le_one))
    (pow_nonneg hs.le k)

end CriticalCensus
