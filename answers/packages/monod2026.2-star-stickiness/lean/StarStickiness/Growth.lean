module

public import StarStickiness.FanUnique
public import StarStickiness.Model

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical

variable {E I X Ω : Type*} [Fintype E] [Nonempty E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

theorem finite_floor {A : Type*} [Finite A] (f : A → ℝ) (h : ∀ a, 0 < f a) :
    ∃ c : ℝ, 0 < c ∧ ∀ a, c ≤ f a := by
  let _ := Fintype.ofFinite A
  by_cases ha : Nonempty A
  · obtain ⟨a,-,hh⟩ := exists_min_image univ f univ_nonempty
    exact ⟨f a,h a,fun b => hh _ (mem_univ b)⟩
  exact ⟨1,zero_lt_one,fun a => False.elim (ha ⟨a⟩)⟩

theorem law_coercive (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) (z v : E → ℝ) :
    Radius (v-z) * (Radius (v-z) - 2 * ∫ y, Radius (z-y) ∂law) ≤
      PopulationLoss law v - PopulationLoss law z := by
  have hi := (first_distance law h2 z).const_mul 2
  have ht := ((integrable_const (Radius (v-z))).sub hi).const_mul (Radius (v-z))
  have h := integral_mono ht (delta_integrable law h2 z v).1 (delta_coercive z v)
  simp only [Pi.sub_apply] at h
  rw [integral_const_mul,integral_sub (integrable_const _) hi,integral_const_mul,
    integral_const,probReal_univ,one_smul,delta_mean law h2] at h
  exact h

theorem outer_margin (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) {C : Finset (Facet E)} {z : E → ℝ}
    (h : ∀ v, fits C v → PopulationLoss law z < PopulationLoss law v) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, fits C v →
      c * Radius (v-z) ≤ PopulationLoss law v - PopulationLoss law z := by
  obtain ⟨u,hu,ho⟩ := Proofs.cone_law_exists C law h2
  let M := 1 + 2 * ∫ y, Radius (z-y) ∂law
  have hM : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (by norm_num) (integral_nonneg fun _ => radius_nn _))
  let δ := PopulationLoss law u - PopulationLoss law z
  have hδ : 0 < δ := sub_pos.mpr (h _ hu)
  let c := min 1 (δ/M)
  have hc : 0 < c := lt_min zero_lt_one (div_pos hδ hM)
  refine ⟨c,hc,fun v hv => ?_⟩
  rcases le_total (Radius (v-z)) M with hl|hh
  · exact (mul_le_mul_of_nonneg_left hl hc.le).trans
      (((le_div_iff₀ hM).mp (min_le_right _ _)).trans (sub_le_sub (ho v hv) le_rfl))
  rw [mul_comm]
  have he : c ≤ 1 := min_le_left _ _
  have hle : c ≤ Radius (v-z) - 2 * ∫ y, Radius (z-y) ∂law := by unfold M at hh; linarith
  exact (mul_le_mul_of_nonneg_left hle (radius_nn _)).trans (law_coercive law h2 z v)

theorem cone_growth (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    {G : Fan E} {z : E → ℝ} (hu : fanUnique G law z) (hs : allSharp G law z)
    (C : Finset (Facet E)) (hc : C ∈ G) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, fits C v →
      c * Radius (v-z) ≤ PopulationLoss law v - PopulationLoss law z := by
  by_cases hz : fits C z
  · have : Finite ↥(tests G z) := Set.finite_coe_iff.mpr (Proofs.tests_finite G z)
    obtain ⟨b,hb,hl⟩ := finite_floor (fun d : ↥(tests G z) => ∫ y, score z d.val y ∂law)
      fun d => hs d.val d.property
    exact ⟨2*b,by positivity,(Proofs.cone_margin law h2 b hz).mpr
      (fun d he ht => hl ⟨d,he,C,hc,ht⟩)⟩
  exact outer_margin law h2 fun v hv =>
    hu v ⟨C,hc,hv⟩ (lt_of_le_of_ne (radius_nn _) fun h => hz (cone_equiv hv h.symm))

theorem sharp_growth (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    {G : Fan E} {z : E → ℝ} (hu : fanUnique G law z) (hs : allSharp G law z) :
    fanGrowth G law z := by
  choose b hb hle using fun C : ↥G => cone_growth law h2 hu hs C.val C.property
  obtain ⟨c,hc,hl⟩ := finite_floor b hb
  refine ⟨c,hc,?_⟩
  rintro v ⟨C,hC,hv⟩
  exact (mul_le_mul_of_nonneg_right (hl ⟨C,hC⟩) (radius_nn _)).trans (hle _ v hv)

theorem growth_perturbs {G : Fan E} {law : Measure (E → ℝ)} {z : E → ℝ}
    (h : fanGrowth G law z) : fanPerturb G law z := by
  obtain ⟨c,hc,hl⟩ := h
  intro y _
  have hM : 0 < 2 * Radius (z-y) + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (radius_nn _)) zero_lt_one
  refine ⟨_,div_pos hc hM,fun t ht ht' v hv hpos => ?_⟩
  have h' := (lt_div_iff₀ hM).mp ht'
  have hp : 0 < c - t * (2 * Radius (z-y)) := by linarith
  have he := mul_le_mul_of_nonneg_left (delta_coercive z v y) ht
  have hh := mul_pos hpos hp
  have hh' := mul_nonneg ht (sq_nonneg (Radius (v-z)))
  linarith [hl v hv]

theorem orbit_segment (z : E → ℝ) {d : E → ℝ} (hd : unit d)
    {s t : ℝ} (ht : t ≤ s) : Radius (along z d t-along z d s) = s-t := by
  have h : along z d s-along z d t = along z d (s-t)-z := by
    ext e
    simp only [along,Pi.sub_apply]
    ring
  rw [radius_symm,h,along_radius _ hd (sub_nonneg.mpr ht)]

theorem perturb_sharp (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    {G : Fan E} {z : E → ℝ} (hz : onFan G z) (h : fanPerturb G law z) :
    fanUnique G law z ∧ allSharp G law z := by
  constructor
  · obtain ⟨ε,hε,h'⟩ := h z hz
    intro u hu hr
    simpa only [zero_mul,add_zero,sub_pos] using h' 0 le_rfl hε u hu hr
  intro d hd
  obtain ⟨he,C,hC,ht⟩ := hd
  obtain ⟨s,hs,hf⟩ := (small_positive.and (eventually_fits ht)).exists
  obtain ⟨ε,hε,h'⟩ := h (along z d s) ⟨C,hC,hf⟩
  let b := ε / 2
  have hb : 0 < b := half_pos hε
  have hbe : b < ε := half_lt_self hε
  have hl : b*s ≤ 2 * ∫ y, score z d y ∂law := by
    apply ge_of_tendsto (Proofs.fan_derivative law h2 z he.1)
    filter_upwards [Ioc_mem_nhdsGT hs,eventually_fits ht] with t ht' ht''
    have hp : 0 < t := ht'.1
    have h0 := h' b hb.le hbe _ ⟨C,hC,ht''⟩ (by rw [along_radius _ he.1 hp.le];exact hp)
    rw [lossDelta,orbit_segment _ he.1 ht'.2,radius_symm z,along_radius _ he.1 hs.le] at h0
    rw [le_div_iff₀ hp]
    have hh := mul_nonneg (mul_nonneg hb.le hp.le) (sub_nonneg.mpr ht'.2)
    linarith
  linarith [mul_pos hb hs]

theorem Proofs.perturb_criterion (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    {G : Fan E} {z : E → ℝ} (hz : onFan G z) :
    (fanPerturb G law z ↔ fanUnique G law z ∧ allSharp G law z) ∧
    (fanGrowth G law z ↔ fanUnique G law z ∧ allSharp G law z) := by
  have hf : fanUnique G law z ∧ allSharp G law z → fanGrowth G law z :=
    fun h => sharp_growth law h2 h.1 h.2
  exact ⟨⟨perturb_sharp law h2 hz,growth_perturbs ∘ hf⟩,
    ⟨perturb_sharp law h2 hz ∘ growth_perturbs,hf⟩⟩

end StarStickinessDraft
