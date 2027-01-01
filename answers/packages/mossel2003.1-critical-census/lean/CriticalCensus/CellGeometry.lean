module

public import CriticalCensus.Coordinates

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem cell_geometry {d : ℕ} (L : Frame d) :
    MeasurableSet (shape L) ∧ Bornology.IsBounded (shape L) ∧ 0 < volume.real (shape L) ∧
    ∀ u : Vec d, (∫ z in shape L, dotProduct u z) = 0 := by
  let B : Vec d := fun _ => 1/2
  let K := L ⁻¹' Set.Icc (-B) B
  have hc : Continuous L := L.toContinuousLinearEquiv.continuous
  have hm : cube d = Set.univ.pi (fun i => Set.Ico ((-B) i) (B i)) := by
    ext
    simp [cube, B, Set.mem_pi]
  have hmc : MeasurableSet (cube d) := by
    rw [hm]
    exact (measurableSet_pi Set.countable_univ).mpr (Or.inl (fun _ _ => measurableSet_Ico))
  have hK : IsCompact K := by
    have he : K = L.symm '' Set.Icc (-B) B := by
      ext z
      constructor
      · intro hz
        exact ⟨L z,hz,L.symm_apply_apply _⟩
      · rintro ⟨w,hw,rfl⟩
        change L (L.symm w) ∈ Set.Icc (-B) B
        rwa [L.apply_symm_apply]
    rw [he]
    exact isCompact_Icc.image L.symm.toContinuousLinearEquiv.continuous
  have hsub : shape L ⊆ K := by
    intro z hz
    change L z ∈ cube d at hz
    exact ⟨fun i => (hz i).1,fun i => (hz i).2.le⟩
  have hb := hK.isBounded.subset hsub
  refine ⟨hmc.preimage hc.measurable, hb, ENNReal.toReal_pos ?_ hb.measure_lt_top.ne, ?_⟩
  · let U := L ⁻¹' Metric.ball (0 : Vec d) (1/2)
    have hu : IsOpen U := Metric.isOpen_ball.preimage hc
    have hpos := hu.measure_pos volume ⟨0, by simp [U]⟩
    refine (lt_of_lt_of_le hpos (measure_mono ?_)).ne'
    intro z hz
    change L z ∈ Metric.ball (0 : Vec d) (1/2) at hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    intro i
    have hi := lt_of_le_of_lt (norm_le_pi_norm (L z) i) hz
    rw [Real.norm_eq_abs,abs_lt] at hi
    exact ⟨hi.1.le,hi.2⟩
  · intro u
    have he : shape L =ᵐ[volume] K := by
      have hdet : LinearMap.det (L : Vec d →ₗ[ℝ] Vec d) ≠ 0 := by
        rw [← LinearEquiv.coe_det]
        exact Units.ne_zero _
      apply (Measure.LinearMap.quasiMeasurePreserving volume _ hdet).preimage_ae_eq
      rw [hm]
      exact Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ => volume)
    rw [setIntegral_congr_set he, ← integral_indicator hK.measurableSet]
    let f := K.indicator (fun z => dotProduct u z)
    have hodd : (fun z => f (-z)) = fun z => -f z := by
      funext z
      have hneg : -z ∈ K ↔ z ∈ K := by
        simp only [K,Set.mem_preimage,Set.mem_Icc,map_neg,neg_le_neg_iff,neg_le]
        tauto
      by_cases hz : z ∈ K
      · simp [f,hz,hneg.mpr hz,dotProduct_neg]
      · simp [f,hz,mt hneg.mp hz]
    have hx := integral_neg_eq_self f volume
    rw [hodd,integral_neg] at hx
    change (∫ z, f z) = 0
    linarith

end CriticalCensus
