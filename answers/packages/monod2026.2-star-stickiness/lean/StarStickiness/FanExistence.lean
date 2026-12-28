module

public import StarStickiness.FanMoment

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical

variable {E I X Ω : Type*} [Fintype E] [Nonempty E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

theorem radius_zero : Radius (0 : E → ℝ) = 0 := by
  obtain ⟨a,b,h⟩ := radius_attained (0 : E → ℝ)
  simpa using h

omit [Fintype E] [Nonempty E] in
theorem closed_cone (C : Finset (Facet E)) : IsClosed {u | fits C u} := by
  have h : {u | fits C u} = ⋂ q : C, {u | 0 ≤ gap q.val u} := by
    ext u
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,fits]
    exact ⟨fun hu q => hu q q.property,fun hu q hq => hu ⟨q,hq⟩⟩
  rw [h]
  apply isClosed_iInter
  intro q
  apply isClosed_le continuous_const
  change Continuous (fun u : E → ℝ => u q.val.1 + u q.val.2.1 - u q.val.2.2.1 - u q.val.2.2.2)
  have he (e : E) : Continuous (fun u : E → ℝ => u e) := continuous_apply _
  exact (((he q.val.1).add (he q.val.2.1)).sub (he q.val.2.2.1)).sub (he q.val.2.2.2)

theorem cone_argmin (C : Finset (Facet E)) (F : (E → ℝ) → ℝ) (hF : Continuous F)
    (hshift : ∀ u v, Radius (u-v) = 0 → F u = F v)
    (M : ℝ) (hM : 0 ≤ M) (hbd : ∀ u, M < Radius u → F 0 ≤ F u) :
    ∃ z, fits C z ∧ z ∈ Set.Icc 0 (fun _ => M) ∧ ∀ u, fits C u → F z ≤ F u := by
  have h0 : (0 : E → ℝ) ∈ Set.Icc (0 : E → ℝ) (fun _ => M) ∩ {u | fits C u} :=
    ⟨⟨le_rfl,fun _ => hM⟩,fun q _ => by simp [gap]⟩
  obtain ⟨z,hz,ho⟩ := (isCompact_Icc.inter_right (closed_cone C)).exists_isMinOn
    ⟨_,h0⟩ hF.continuousOn
  refine ⟨z,hz.2,hz.1,fun u hu => ?_⟩
  rcases lt_or_ge M (Radius u) with h|h
  · exact (ho h0).trans (hbd u h)
  let v := fun e => u e - lo u
  have hv : Radius (v-u) = 0 := by
    obtain ⟨a,b,hab⟩ := radius_attained (v-u)
    rw [hab]
    simp only [v,Pi.sub_apply]
    ring
  have hc : fits C v := fun q hq => by unfold v; rw [gap_shift];exact hu _ hq
  have hb : v ∈ Set.Icc 0 (fun _ => M) :=
    ⟨fun e => sub_nonneg.mpr (lo_le _ _),fun e =>
      le_trans (sub_le_sub (le_hi _ _) le_rfl) h⟩
  exact (ho ⟨hb,hc⟩).trans_eq (hshift v u hv)

theorem Proofs.cone_sample_exists (C : Finset (Facet E)) (weight : I → ℝ) (data : I → E → ℝ)
    (hw : ∀ i, 0 ≤ weight i) :
    ∃ z, fits C z ∧ coneOptimal C weight data z := by
  let M := ∑ i, 2 * Radius (data i)
  have hn (i : I) : 0 ≤ 2 * Radius (data i) := mul_nonneg (by norm_num) (radius_nn _)
  have hM : 0 ≤ M := sum_nonneg fun i _ => hn i
  have hb (u : E → ℝ) (hu : M < Radius u) :
      SampleLoss weight data 0 ≤ SampleLoss weight data u := by
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
    have h : 2 * Radius (data i) ≤ M := single_le_sum (fun j _ => hn j) (mem_univ i)
    have hc := delta_coercive 0 u (data i)
    rw [lossDelta,radius_symm 0 (data i),sub_zero,sub_zero] at hc
    have hp := mul_nonneg (radius_nn u) (sub_nonneg.mpr (h.trans hu.le))
    change Radius (0-data i) ^ 2 ≤ Radius (u-data i) ^ 2
    rw [radius_symm,sub_zero]
    linarith
  obtain ⟨z,hz,-,ho⟩ := cone_argmin C _ (continuous_loss weight data)
    (fun _ _ h => sample_agree h weight data) M hM hb
  exact ⟨_,hz,ho⟩

omit [Fintype E] [Nonempty E] in
theorem fan_min {G : Fan E} (hG : G.Nonempty) (F : (E → ℝ) → ℝ)
    (hm : ∀ C ∈ G, ∃ z, fits C z ∧ ∀ u, fits C u → F z ≤ F u) :
    ∃ z, onFan G z ∧ ∀ u, onFan G u → F z ≤ F u := by
  choose z hz hf using fun C : G => hm _ C.property
  have hh : Nonempty ↥G := hG.to_subtype
  obtain ⟨C,-,hc⟩ := exists_min_image univ (fun i => F (z i)) univ_nonempty
  refine ⟨z C,⟨C,C.property,hz C⟩,?_⟩
  rintro u ⟨U,hU,hu⟩
  exact (hc ⟨U,hU⟩ (mem_univ _)).trans (hf _ u hu)

theorem Proofs.fan_sample_exists {G : Fan E} (hG : G.Nonempty) (weight : I → ℝ)
    (data : I → E → ℝ) (hw : ∀ i, 0 ≤ weight i) :
    ∃ z, onFan G z ∧ ∀ u, onFan G u → SampleLoss weight data z ≤ SampleLoss weight data u := by
  exact fan_min hG (SampleLoss weight data) (fun C _ => Proofs.cone_sample_exists C weight data hw)

theorem population_agree (law : Measure (E → ℝ)) {z u : E → ℝ} (h : Radius (u-z) = 0) :
    PopulationLoss law u = PopulationLoss law z := by
  exact integral_congr_ae (Eventually.of_forall fun y => congrArg (fun r => r ^ 2) (radius_agree h y))

theorem fan_continuous (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) : Continuous (PopulationLoss law) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let M := 2 * ∫ y, Radius (z-y) ∂law
  have hr : Tendsto (fun u => Radius (u-z)) (𝓝 z) (𝓝 0) := by
    have h : Continuous (fun u => Radius (u-z)) :=
      continuous_radius.comp (continuous_id.sub continuous_const)
    simpa only [sub_self,radius_zero] using h.continuousAt (x := z) |>.tendsto
  have hb : Tendsto (fun u => Radius (u-z) * (M + Radius (u-z))) (𝓝 z) (𝓝 0) := by
    simpa using hr.mul (hr.const_add M)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun u => ?_) hb
  rw [Real.norm_eq_abs,← delta_mean law h2]
  have hi := (first_distance law h2 z).const_mul 2
  have hu := (hi.add (integrable_const (Radius (u-z)))).const_mul (Radius (u-z))
  have h := integral_mono (delta_integrable law h2 z u).1.abs hu (delta_bound z u)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add hi (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at h
  exact abs_integral_le_integral_abs.trans h

theorem Proofs.cone_law_exists (C : Finset (Facet E)) (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) :
    ∃ z, fits C z ∧ ∀ u, fits C u → PopulationLoss law z ≤ PopulationLoss law u := by
  let M := 2 * ∫ y, Radius (0-y) ∂law
  have hM : 0 ≤ M := mul_nonneg (by norm_num) (integral_nonneg fun _ => radius_nn _)
  have hb (u : E → ℝ) (hu : M < Radius u) : PopulationLoss law 0 ≤ PopulationLoss law u := by
    have hi := (first_distance law h2 0).const_mul 2
    have ht := ((integrable_const (Radius (u-0))).sub hi).const_mul (Radius (u-0))
    have h := integral_mono ht (delta_integrable law h2 0 u).1 (delta_coercive 0 u)
    simp only [Pi.sub_apply] at h
    rw [integral_const_mul,integral_sub (integrable_const _) hi,integral_const_mul,
      integral_const,probReal_univ,one_smul,delta_mean law h2,sub_zero] at h
    exact sub_nonneg.mp ((mul_nonneg (radius_nn u) (sub_nonneg.mpr hu.le)).trans h)
  obtain ⟨z,hz,-,ho⟩ := cone_argmin C _ (fan_continuous law h2)
    (fun _ _ h => population_agree law h) M hM hb
  exact ⟨_,hz,ho⟩

theorem Proofs.fan_law_exists {G : Fan E} (hG : G.Nonempty) (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) :
    ∃ z, onFan G z ∧ ∀ u, onFan G u → PopulationLoss law z ≤ PopulationLoss law u := by
  exact fan_min hG _ (fun C _ => Proofs.cone_law_exists C law h2)

end StarStickinessDraft
