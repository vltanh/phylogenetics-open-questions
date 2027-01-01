module

public import CriticalCensus.Tiles

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

private theorem mul_tile_eq {d : ℕ} (L : Frame d) {s : ℝ} (hs : 0 < s)
    (x : Vec d) (f : Vec d → ℝ) :
    (fun z => f z * tile L s x z) = fun z =>
      (shape L).indicator (fun u => f (s⁻¹ • u + x)) (s • (z-x)) *
        (s^d / volume.real (shape L)) := by
  funext z
  by_cases hz : s • (z-x) ∈ shape L <;> simp [tile, hz, inv_smul_smul₀ hs.ne']

theorem tile_integrable {d : ℕ} (L : Frame d) {s : ℝ} (hs : 0 < s)
    (x : Vec d) {f : Vec d → ℝ} (hf : Continuous f) :
    Integrable (fun z => f z * tile L s x z) := by
  rw [mul_tile_eq L hs x f]
  have hc : Continuous (fun u : Vec d => f (s⁻¹ • u + x)) := by fun_prop
  have hi : Integrable ((shape L).indicator (fun u => f (s⁻¹ • u + x))) := by
    rw [integrable_indicator_iff (cell_geometry L).1]
    exact (hc.continuousOn.integrableOn_compact
      (cell_geometry L).2.1.isCompact_closure).mono_set subset_closure
  exact ((hi.comp_smul hs.ne').comp_sub_right x).mul_const _

theorem tile_integral {d : ℕ} (L : Frame d) {s : ℝ} (hs : 0 < s)
    (x : Vec d) (f : Vec d → ℝ) :
    (∫ z, f z * tile L s x z) =
      (∫ u in shape L, f (s⁻¹ • u + x)) / volume.real (shape L) := by
  let g := (shape L).indicator (fun u => f (s⁻¹ • u + x))
  have hd : Module.finrank ℝ (Vec d) = d := by simp [Vec]
  rw [mul_tile_eq L hs x f, integral_mul_const,
    integral_sub_right_eq_self (fun z => g (s • z)) x,
    Measure.integral_comp_smul_of_nonneg volume g s (hR := hs.le), hd, smul_eq_mul]
  unfold g
  rw [integral_indicator (cell_geometry L).1, ← mul_div_assoc, mul_right_comm,
    inv_mul_cancel₀ (pow_ne_zero d hs.ne'), one_mul]

end CriticalCensus
