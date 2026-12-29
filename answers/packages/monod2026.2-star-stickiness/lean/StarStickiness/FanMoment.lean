module

public import StarStickiness.FanTies

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical

variable {E I X Ω : Type*} [Fintype E] [Nonempty E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

theorem delta_bound (z u y : E → ℝ) :
    |lossDelta z u y| ≤ Radius (u-z) * (2 * Radius (z-y) + Radius (u-z)) := by
  rw [lossDelta,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (radius_nn _) (radius_nn _)),mul_comm]
  exact mul_le_mul (radius_comparison u z y) (by linarith [radius_triangle u z y])
    (add_nonneg (radius_nn _) (radius_nn _)) (radius_nn _)

theorem delta_coercive (z u y : E → ℝ) :
    Radius (u-z) * (Radius (u-z) - 2 * Radius (z-y)) ≤ lossDelta z u y := by
  have h := radius_triangle u y z
  rw [radius_symm y z] at h
  have hh := radius_comparison u z y
  have h' := (abs_le.mp hh).1
  have hf : |Radius (u-z)-Radius (z-y)| ≤ Radius (u-y) := abs_le.mpr ⟨by linarith,by linarith⟩
  have hp := pow_le_pow_left₀ (abs_nonneg _) hf 2
  rw [sq_abs] at hp
  unfold lossDelta
  linarith

omit [Nonempty E] in
theorem delta_measurable (z u : E → ℝ) : Measurable (lossDelta z u) :=
  (measurable_square u).sub (measurable_square z)

theorem first_distance (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) (z : E → ℝ) :
    Integrable (fun y => Radius (z-y)) law := by
  have hm : MeasurePreserving (fun y => y-z) law (law.map fun y => y-z) := ⟨measurable_center z,rfl⟩
  exact (hm.integrable_comp_of_integrable (integral_radius _ (shifted_moment law h2 z))).congr
    (Eventually.of_forall fun y => radius_symm _ _)

theorem delta_integrable (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) (z u : E → ℝ) :
    Integrable (lossDelta z u) law ∧ Integrable (fun y => lossDelta z u y ^ 2) law := by
  refine ⟨(integral_square law h2 u).sub (integral_square law h2 z),?_⟩
  let r := Radius (u-z)
  have hu : Integrable (fun y => Radius (u-y) ^ 2) law := integral_square _ h2 u
  have hz : Integrable (fun y => Radius (z-y) ^ 2) law := integral_square _ h2 z
  refine ((hu.add hz).const_mul (2 * r ^ 2)).mono'
    ((delta_measurable z u).pow_const 2).aestronglyMeasurable ?_
  filter_upwards with y
  change ‖lossDelta z u y ^ 2‖ ≤ 2 * r ^ 2 * (Radius (u-y) ^ 2 + Radius (z-y) ^ 2)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),lossDelta,sq_sub_sq,mul_pow]
  have ha : (Radius (u-y) - Radius (z-y)) ^ 2 ≤ r ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (radius_comparison u z y) 2
  have hb : (Radius (u-y) + Radius (z-y)) ^ 2 ≤ 2 * (Radius (u-y) ^ 2 + Radius (z-y) ^ 2) :=
    by nlinarith [sq_nonneg (Radius (u-y)-Radius (z-y))]
  exact (mul_le_mul hb ha (sq_nonneg _) (by positivity)).trans_eq (by ring)

theorem delta_mean (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) (z u : E → ℝ) :
    (∫ y, lossDelta z u y ∂law) = PopulationLoss law u - PopulationLoss law z :=
  integral_sub (integral_square law h2 u) (integral_square law h2 z)

theorem fan_quotient (z : E → ℝ) {d : E → ℝ} (hd : unit d) (y : E → ℝ) :
    Tendsto (fun t => lossDelta z (along z d t) y / t) (𝓝[>] 0) (𝓝 (2 * score z d y)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hl : Tendsto (fun t : ℝ => 2 * score z d y + t * direction (y-z) d ^ 2)
      (𝓝[>] 0) (𝓝 (2 * score z d y)) := by
    simpa using (tendsto_const_nhds (x := 2 * score z d y) (f := 𝓝[>] (0 : ℝ))).add
      (ht.mul_const (direction (y-z) d ^ 2))
  apply hl.congr'
  filter_upwards [small_positive,Proofs.along_distance z hd y] with t h he
  rw [lossDelta,he,radius_symm z y,eq_div_iff h.ne',score]
  ring

theorem Proofs.fan_derivative (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) (z : E → ℝ) {d : E → ℝ} (hd : unit d) :
    Tendsto (fun t : ℝ => (PopulationLoss law (along z d t) - PopulationLoss law z) / t)
      (𝓝[>] 0) (𝓝 (2 * ∫ y, score z d y ∂law)) := by
  have hb (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) (y : E → ℝ) :
      ‖lossDelta z (along z d t) y / t‖ ≤ 2 * Radius (z-y) + 1 := by
    have h := delta_bound z (along z d t) y
    rw [along_radius z hd ht.le] at h
    rw [Real.norm_eq_abs,abs_div,abs_of_pos ht,div_le_iff₀ ht,mul_comm _ t]
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ht') ht.le)
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := fun t y => lossDelta z (along z d t) y / t)
    (f := fun y => 2 * score z d y) (μ := law) (l := 𝓝[>] 0) (fun y => 2 * Radius (z-y) + 1)
    (Eventually.of_forall fun t => (((delta_integrable law h2 _ _).1).div_const t).aestronglyMeasurable)
    ((show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioc (0 : ℝ) 1 from Ioc_mem_nhdsGT zero_lt_one).mono
      fun t ht => Eventually.of_forall (hb t ht.1 ht.2))
    (((first_distance law h2 z).const_mul 2).add (integrable_const 1))
    (Eventually.of_forall (fan_quotient z hd))
  rw [integral_const_mul] at h
  apply h.congr'
  filter_upwards with t
  rw [integral_div,delta_mean law h2]

end StarStickinessDraft
