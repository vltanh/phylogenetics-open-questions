module

public import StarStickiness.ConeCosts
public import StarStickiness.Model

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Classical

variable {E I X Ω : Type*} [Fintype E] [Nonempty E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

def coneTests (C : Finset (Facet E)) (z : E → ℝ) : Finset (E → ℝ) :=
  (show {d | elementary d ∧ tangent C z d}.Finite from
    elementary_finite.subset fun _ h => h.1).toFinset

omit [Nonempty E] in
theorem coneTests_mem {C : Finset (Facet E)} {z d : E → ℝ} :
    d ∈ coneTests C z ↔ elementary d ∧ tangent C z d :=
  Set.Finite.mem_toFinset _

theorem Proofs.exclusion_tests (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) {C : Finset (Facet E)} {z : E → ℝ}
    (h : ∀ u, fits C u → PopulationLoss law z < PopulationLoss law u) :
    ∃ H, (∀ f ∈ H, scoreTest law f) ∧ separates {C} z 0 H := by
  obtain ⟨u,hu,ho⟩ := Proofs.cone_law_exists C law h2
  have hd := (Proofs.cone_law_criterion law h2 hu).mp ho
  let a := 2 * (∫ y, Radius (z-y) ∂law) + 1
  let b := a + Radius (u-z)
  have ha : 0 < a := add_pos_of_nonneg_of_pos
    (mul_nonneg (by norm_num) (integral_nonneg fun _ => radius_nn _)) zero_lt_one
  have hb : 0 ≤ b := add_nonneg ha.le (radius_nn _)
  let far := fun y => a - 2 * Radius (z-y)
  let near := fun d y => lossDelta z u y + 2*b*score u d y
  have hfar : scoreTest law far := by
    have hma : Measurable (fun y => Radius (z-y)) :=
      measurable_radius.comp (measurable_const.sub measurable_id)
    have hm : MeasurePreserving (fun y => y-z) law (law.map fun y => y-z) :=
      ⟨measurable_center z,rfl⟩
    have h1 : MemLp (fun y => Radius (z-y)) 2 law := by
      rw [memLp_two_iff_integrable_sq hma.aestronglyMeasurable]
      simp_rw [radius_symm z]
      exact hm.integrable_comp_of_integrable (shifted_moment law h2 z)
    refine ⟨measurable_const.sub (measurable_const.mul hma),
      (memLp_const _).sub (h1.const_mul 2),?_⟩
    unfold far
    rw [integral_sub (integrable_const a) ((first_distance law h2 z).const_mul 2),
      integral_const_mul,integral_const,probReal_univ,one_smul]
    unfold a
    linarith
  have hdel : scoreTest law (lossDelta z u) := by
    have hm := delta_measurable z u
    exact ⟨hm,(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
      (delta_integrable law h2 z u).2,by rw [delta_mean law h2];exact sub_pos.mpr (h u hu)⟩
  have hnear (d) (he : d ∈ coneTests C u) : scoreTest law (near d) := by
    obtain ⟨he,ht⟩ := coneTests_mem.mp he
    have hg := fan_score_measurable u d
    have hi : MemLp (score u d) 2 law :=
      (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr (fan_score_integrable law h2 u d).2
    refine ⟨hdel.1.add (measurable_const.mul hg),hdel.2.1.add (hi.const_mul (2*b)),?_⟩
    unfold near
    rw [integral_add (delta_integrable law h2 z u).1
      ((fan_score_integrable law h2 u d).1.const_mul (2*b)),integral_const_mul]
    exact add_pos_of_pos_of_nonneg hdel.2.2 (mul_nonneg (by positivity) (hd d he ht))
  let H := insert far (insert (lossDelta z u) ((coneTests C u).image near))
  refine ⟨H,?_,?_⟩
  · intro f hf
    simp only [H,mem_insert,mem_image] at hf
    rcases hf with rfl|rfl|⟨d,he,rfl⟩
    · exact hfar
    · exact hdel
    exact hnear d he
  intro x m hh v hv _ _
  obtain ⟨C',hC',hv⟩ := hv
  rw [mem_singleton.mp hC'] at hv
  rcases le_total a (Radius (v-z)) with h'|h'
  · exact far_cost ha (hh far (mem_insert_self ..)) h'
  have hr : Radius (v-u) ≤ b := by
    have ht := radius_triangle v z u
    rw [radius_symm z u] at ht
    exact ht.trans (add_le_add h' le_rfl)
  refine near_cost hu hv hr ?_ ?_
  · rw [← sub_pos,prefix_diff]
    exact hh _ (mem_insert_of_mem (mem_insert_self ..))
  intro d he ht
  rw [prefix_diff,prefix_score,mul_sum,← sum_add_distrib]
  exact hh (near d) (mem_insert_of_mem (mem_insert_of_mem
    (mem_image_of_mem near (coneTests_mem.mpr ⟨he,ht⟩))))


end StarStickinessDraft
