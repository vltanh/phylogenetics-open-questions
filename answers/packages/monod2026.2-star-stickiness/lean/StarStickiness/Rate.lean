module

public import StarStickiness.Risk

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Classical

variable {E I X Ω : Type*} [Fintype E] [Nonempty E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

theorem radial_tests (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) {G : Fan E} {z : E → ℝ}
    (hu : fanUnique G law z) {r b : ℝ} (hr : 0 ≤ r)
    (hh : ∀ d ∈ tests G z, 0 < ∫ y, radial z d r b y ∂law) :
    ∃ H, (∀ f ∈ H, scoreTest law f) ∧ separates G z r H := by
  have hcon (C : ↥G) : ∃ H, (∀ f ∈ H, scoreTest law f) ∧ separates {C.val} z r H := by
    by_cases hz : fits C.val z
    · let F := fun d => radial z d r b
      let H := (coneTests C.val z).image F
      refine ⟨H,?_,?_⟩
      · intro f hf
        obtain ⟨d,he,rfl⟩ := mem_image.mp hf
        obtain ⟨he,ht⟩ := coneTests_mem.mp he
        obtain ⟨hm,hi⟩ := radial_moments law h2 z d r b
        exact ⟨hm,hi,hh d ⟨he,C.val,C.property,ht⟩⟩
      intro x m hx v hv hs hs'
      obtain ⟨C',hC,hv⟩ := hv
      rw [mem_singleton.mp hC] at hv
      let A (d) := ∑ i ∈ range m, F d (x i)
      have hA : affinePieces A := by
        intro d u w t hj hk he
        simp only [A,← sum_sub_distrib,mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun i _ => radial_pieces z (x i) r b d u w t hj hk he
      obtain ⟨d,hd,hc,hl⟩ := hA.elementary_le (normalize_unit hs)
      have ht := hc.tangent ((normalize_coarser hs).tangent (tangent_segment hz hv))
      have hp := hx (F d) (mem_image_of_mem F (coneTests_mem.mpr ⟨hd,ht⟩))
      apply sub_pos.mp
      change 0 < prefixLoss x m v - prefixLoss x m z
      rw [prefix_diff]
      refine (mul_pos hs (lt_of_lt_of_le hp hl)).trans_le ?_
      rw [show A (normalizeDir (v-z)) = ∑ i ∈ range m, F (normalizeDir (v-z)) (x i) from rfl,
        mul_sum]
      exact sum_le_sum fun i _ => radial_bound z v (x i) hr b hs hs'
    have hlt (v) (hv : fits C.val v) : PopulationLoss law z < PopulationLoss law v :=
      hu v ⟨C.val,C.property,hv⟩ (lt_of_le_of_ne (radius_nn _) fun he =>
        hz (cone_equiv hv he.symm))
    obtain ⟨H,hg,h⟩ := Proofs.exclusion_tests law h2 hlt
    exact ⟨H,hg,fun x m hx v hv hs _ => h x m hx v hv hs hs.le⟩
  choose H hg hs using hcon
  refine ⟨univ.biUnion H,?_,?_⟩
  · intro f hf
    obtain ⟨C,-,hf⟩ := mem_biUnion.mp hf
    exact hg C f hf
  rintro x m hx v ⟨C,hC,hv⟩ hpos hle
  let D : ↥G := ⟨C,hC⟩
  exact hs D x m (fun f hf => hx f (mem_biUnion.mpr ⟨D,mem_univ _,hf⟩)) v
    ⟨C,mem_singleton_self C,hv⟩ hpos hle

theorem Proofs.sampling_tests (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) {G : Fan E} {z : E → ℝ}
    (hu : fanUnique G law z) {r : ℝ} (hr : 0 ≤ r)
    (hh : allSharp G law z ∨
      (0 < r ∧ ∀ d ∈ tests G z, 0 < ∫ y, positivePart z d y ∂law)) :
    ∃ H, (∀ f ∈ H, scoreTest law f) ∧ separates G z r H := by
  rcases hh with h|⟨hr',hp⟩
  · refine radial_tests law h2 hu (b := 0) hr (fun d hd => ?_)
    rw [radial_mean law h2]
    simpa using mul_pos (by norm_num : (0:ℝ)<2) (h d hd)
  have : Finite ↥(tests G z) := (Proofs.tests_finite G z).to_subtype
  obtain ⟨b,hb,hl⟩ := finite_floor (fun d : ↥(tests G z) =>
    ∫ y, positivePart z d.val y ∂law) (fun d => hp d.val d.property)
  refine radial_tests law h2 hu (b := b) hr (fun d hd => ?_)
  obtain ⟨he,C,hC,ht⟩ := hd
  have h (v) (hv : fits C v) : PopulationLoss law z ≤ PopulationLoss law v := by
    rcases (radius_nn (v-z)).eq_or_lt with hv'|hv'
    · exact (population_agree law hv'.symm).ge
    exact (hu v ⟨C,hC,hv⟩ hv').le
  exact (mul_pos hr' (sq_pos_of_pos hb)).trans_le (radial_lower law h2 ht.1 h hb.le
    (fun u he' ht' => hl ⟨u,he',C,hC,ht'⟩) hr d he ht)


end StarStickinessDraft
