module

public import StarStickiness.ConeLaw

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical

variable {E I X Ω : Type*} [Fintype E] [Nonempty E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

theorem cone_law_radii (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) {C : Finset (Facet E)} {z u : E → ℝ}
    (hz : fits C z) (h : ∀ v, fits C v → PopulationLoss law z ≤ PopulationLoss law v)
    (hu : fits C u) (he : PopulationLoss law u = PopulationLoss law z) :
    ∀ᵐ y ∂law, Radius (u-y) = Radius (z-y) := by
  rcases (radius_nn (u-z)).eq_or_lt with hr|hr
  · exact Eventually.of_forall fun y => radius_agree hr.symm y
  have hs := integral_lower law h2 hz hu hr 0 ((Proofs.cone_law_criterion law h2 hz).mp h)
  let g (y : E → ℝ) := lossDelta z u y - 2 * score z (u-z) y
  have hi : Integrable g law :=
    (delta_integrable law h2 z u).1.sub ((fan_score_integrable law h2 z (u-z)).1.const_mul 2)
  have hn : 0 ≤ᵐ[law] g := Eventually.of_forall fun y =>
    sub_nonneg.mpr ((le_add_of_nonneg_right (sq_nonneg _)).trans (pointwise_gap u z y))
  have hl : (∫ y, g y ∂law) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hn)
    unfold g
    rw [integral_sub (delta_integrable law h2 z u).1
      ((fan_score_integrable law h2 z (u-z)).1.const_mul 2),integral_const_mul,delta_mean law h2]
    linarith
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hi).mp hl] with y hy
  change lossDelta z u y - 2 * score z (u-z) y = 0 at hy
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith [pointwise_gap u z y])
    (sq_nonneg _)))

omit [Nonempty E] in
theorem cone_law_monotone (law : Measure (E → ℝ)) (d : E → ℝ)
    (h : ∀ᵐ y ∂law, Radius (d-y) = Radius y) :
    ∀ e f, lawArcs law e f → d f ≤ d e := by
  intro e f harc
  by_contra! hlt
  apply harc
  refine ⟨d f-d e,sub_pos.mpr hlt,?_⟩
  filter_upwards [h] with y hy
  have hle := diff_le (d-y) f e
  rw [hy,Pi.sub_apply,Pi.sub_apply] at hle
  linarith

omit [Nonempty E] in
theorem cone_law_step (law : Measure (E → ℝ)) {d : E → ℝ} (hd : unit d)
    (h : ∀ e f, lawArcs law e f → d f ≤ d e) (e f : E) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᵐ y ∂law, (t*d f - y f) - (t*d e - y e) ≤ Radius y := by
  rcases le_or_gt (d f) (d e) with hle|hlt
  · filter_upwards [small_positive] with t ht
    filter_upwards with y
    linarith [diff_le y e f,mul_le_mul_of_nonneg_left hle ht.le]
  have hn : ¬ lawArcs law e f := fun h' => hlt.not_ge (h _ _ h')
  obtain ⟨a,ha,hgap⟩ := not_not.mp hn
  filter_upwards [Ioc_mem_nhdsGT ha] with t ht
  filter_upwards [hgap] with y hy
  have h1 := mul_le_mul_of_nonneg_left ((diff_le d f e).trans_eq (unit_radius hd))
    (show 0 < t from ht.1).le
  linarith [ht.2]

theorem cone_law_nonincrease (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) {z d : E → ℝ} (hd : unit d)
    (h : ∀ e f, lawArcs (law.map fun y => y-z) e f → d f ≤ d e) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, PopulationLoss law (along z d t) ≤ PopulationLoss law z := by
  let ρ := law.map fun y => y-z
  filter_upwards [eventually_all.mpr fun e =>
    eventually_all.mpr (cone_law_step ρ hd h e)] with t ht
  have hr : ∀ᵐ y ∂ρ, Radius (fun e => t * d e - y e) ≤ Radius y := by
    filter_upwards [ae_all_iff.mpr fun e => ae_all_iff.mpr (ht e)] with y hy
    exact radius_le fun f e => hy e f
  have he : along z d t = z + (fun e => t * d e) := rfl
  rw [he,← shift_population,← center_population law z,population_zero]
  exact integral_mono_ae (integral_square _ (shifted_moment law h2 z) _) (shifted_moment law h2 z)
    (hr.mono fun _ h' => pow_le_pow_left₀ (radius_nn _) h' 2)

theorem Proofs.cone_law_tie (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    {C : Finset (Facet E)} {z : E → ℝ} (hz : fits C z)
    (h : ∀ u, fits C u → PopulationLoss law z ≤ PopulationLoss law u) :
    (∃ u, fits C u ∧ 0 < Radius (u-z) ∧ PopulationLoss law u = PopulationLoss law z) ↔
      ∃ d, elementary d ∧ tangent C z d ∧
        ∀ e f, lawArcs (law.map fun y => y-z) e f → d f ≤ d e := by
  constructor
  · rintro ⟨u,hu,hr,he⟩
    have hr' := cone_law_radii law h2 hz h hu he
    have hy : ∀ᵐ y ∂(law.map fun y => y-z), Radius ((u-z)-y) = Radius y := by
      have hm : Measurable (fun y => (u-z)-y) := measurable_const.sub measurable_id
      have hm' : Measurable (fun y => Radius ((u-z)-y)) := measurable_radius.comp hm
      rw [ae_map_iff (measurable_center z).aemeasurable
        (measurableSet_eq_fun hm' measurable_radius)]
      filter_upwards [hr'] with y hy
      rw [sub_sub_sub_cancel_right,hy,radius_symm]
    obtain ⟨d,hd,hc,-⟩ := (integral_pieces law h2 z).elementary_le (normalize_unit hr)
    have hc' := (normalize_coarser hr).trans hc
    exact ⟨_,hd,hc'.tangent (tangent_segment hz hu),fun e f ha =>
      hc'.order (cone_law_monotone _ _ hy e f ha)⟩
  rintro ⟨d,hd,ht,ha⟩
  obtain ⟨t,hf,hp,hl⟩ := ((eventually_fits ht).and (small_positive.and
    (cone_law_nonincrease law h2 hd.1 ha))).exists
  exact ⟨_,hf,by rw [along_radius _ hd.1 hp.le]; exact hp,hl.antisymm (h _ hf)⟩

end StarStickinessDraft
