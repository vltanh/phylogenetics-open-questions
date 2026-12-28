module

public import StarStickiness.Rate

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Classical

variable {E I X Ω : Type*} [Fintype E] [Nonempty E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

theorem Proofs.finite_variance (weight : I → ℝ) (data : I → E → ℝ) (hw : ∀ i, 0 < weight i)
    {C : Finset (Facet E)} {z : E → ℝ} (hz : fits C z) (h : coneOptimal C weight data z) :
    (¬ ∃ v, fits C v ∧ 0 < Radius (v-z) ∧ SampleLoss weight data v = SampleLoss weight data z) ↔
      (∀ d, elementary d → tangent C z d → 0 < ∑ i, weight i * positivePart z d (data i)) := by
  rw [Proofs.cone_tie weight data hw hz h]
  constructor
  · intro hh d he ht
    apply sum_pos' (fun i _ => mul_nonneg (hw i).le (le_max_left _ _))
    by_contra! hn
    have hdir (i : I) : direction (data i-z) d ≤ 0 :=
      (le_max_right _ _).trans (nonpos_of_mul_nonpos_right (hn i (mem_univ _)) (hw i))
    refine hh ⟨?_,d,he,ht,?_⟩
    · intro i h'
      obtain ⟨a,b,ha,hb,_⟩ := unit_extrema he.1
      have hc := constant_of_radius (show Radius (data i-z) = 0 from h')
      have hmin : b ∈ MinimumSet (data i-z) :=
        mem_filter.mpr ⟨mem_univ _,fun f => (hc b f).le⟩
      have hmax : a ∈ MaximumSet (data i-z) :=
        mem_filter.mpr ⟨mem_univ _,fun f => (hc f a).le⟩
      have hle := hdir i
      rw [direction_contrast,contrast] at hle
      linarith [(high_spec _ d).2 _ hmin,(low_spec _ d).2 _ hmax]
    intro i
    have hle (j) (_ : j ∈ univ) : weight j * score z d (data j) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hw j).le
        (mul_nonpos_of_nonneg_of_nonpos (radius_nn _) (hdir j))
    have hs := (Proofs.cone_criterion weight data (fun i => (hw i).le) hz).mp h d he ht
    have hzero := (sum_eq_zero_iff_of_nonpos hle).mp ((sum_nonpos hle).antisymm hs)
    exact (mul_eq_zero.mp (hzero i (mem_univ _))).resolve_left (hw i).ne'
  rintro hh ⟨hn,d,he,ht,h0⟩
  apply (hh _ he ht).ne'
  apply sum_eq_zero
  intro i _
  have hdir : direction (data i-z) d = 0 :=
    (mul_eq_zero.mp (h0 i)).resolve_left (hn i)
  simp [positivePart,hdir]

theorem Proofs.variance_global (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) {G : Fan E} {z : E → ℝ}
    (hu : fanUnique G law z)
    (hp : ∀ d ∈ tests G z, 0 < ∫ y, positivePart z d y ∂law) :
    ∃ k : ℝ, 0 < k ∧ ∀ v, onFan G v →
      k * Radius (v-z)^2 ≤ PopulationLoss law v - PopulationLoss law z := by
  have : Finite ↥(tests G z) := (Proofs.tests_finite G z).to_subtype
  obtain ⟨b,hb,hl⟩ := finite_floor (fun d : ↥(tests G z) =>
    ∫ y, positivePart z d.val y ∂law) (fun d => hp d.val d.property)
  have hall (C : ↥G) : ∃ k : ℝ, 0 < k ∧ ∀ v, fits C.val v →
      k * Radius (v-z)^2 ≤ PopulationLoss law v - PopulationLoss law z := by
    by_cases hz : fits C.val z
    · have h (v) (hv : fits C.val v) : PopulationLoss law z ≤ PopulationLoss law v := by
        rcases (radius_nn (v-z)).eq_or_lt with hv'|hv'
        · exact (population_agree law hv'.symm).ge
        exact (hu v ⟨C.val,C.property,hv⟩ hv').le
      exact ⟨b^2,sq_pos_of_pos hb,fun v hv => Proofs.variance_bound law h2 hz h hb.le
        (fun d he ht => hl ⟨_,he,C.val,C.property,ht⟩) hv⟩
    have hlt (v) (hv : fits C.val v) : PopulationLoss law z < PopulationLoss law v :=
      hu v ⟨C.val,C.property,hv⟩ (lt_of_le_of_ne (radius_nn _) fun he =>
        hz (cone_equiv hv he.symm))
    obtain ⟨c,hc,hl'⟩ := outer_margin law h2 hlt
    let a := 2 * ∫ y, Radius (z-y) ∂law
    have ha : 0 ≤ a := mul_nonneg (by norm_num) (integral_nonneg fun _ => radius_nn _)
    refine ⟨c / (c+a),by positivity,fun v hv => ?_⟩
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right (hl' _ hv) ha
    have h2' := mul_le_mul_of_nonneg_right (law_coercive law h2 z v) hc.le
    unfold a at *
    linarith
  choose k hk hh using hall
  obtain ⟨c,hc,hl'⟩ := finite_floor k hk
  refine ⟨c,hc,?_⟩
  rintro v ⟨C,hC,hv⟩
  exact (mul_le_mul_of_nonneg_right (hl' ⟨C,hC⟩) (sq_nonneg _)).trans (hh _ v hv)


end StarStickinessDraft
