module

public import StarStickiness.Faces
public import StarStickiness.Scores

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical

variable {E I X Ω : Type*} [Fintype E] [Nonempty E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

theorem direction_on {d u : E → ℝ} (h : coarser d u) (y : E → ℝ) :
    direction y u = u (highMin y d) - u (lowMax y d) := by
  let a : ↥(MinimumSet y) := ⟨highMin y d,(high_spec y d).1⟩
  let b : ↥(MaximumSet y) := ⟨lowMax y d,(low_spec y d).1⟩
  have : Nonempty ↥(MinimumSet y) := ⟨a⟩
  have : Nonempty ↥(MaximumSet y) := ⟨b⟩
  have h₁ : (⨆ e : ↥(MinimumSet y), u e.val) = u a.val :=
    hi_eq (u := fun e : ↥(MinimumSet y) => u e.val) fun f => h.order ((high_spec y d).2 _ f.property)
  have h₂ : (⨅ e : ↥(MaximumSet y), u e.val) = u b.val :=
    lo_eq (u := fun e : ↥(MaximumSet y) => u e.val) fun f => h.order ((low_spec y d).2 _ f.property)
  exact congrArg₂ (· - ·) h₁ h₂

theorem direction_contrast (y d : E → ℝ) : direction y d = contrast y d :=
  direction_on (d := d) (u := d) (fun _ h => h) y

theorem direction_bound (y d : E → ℝ) : |direction y d| ≤ Radius d := by
  rw [direction_contrast,contrast,abs_le]
  exact ⟨by linarith [diff_le d (lowMax y d) (highMin y d)],diff_le _ _ _⟩

theorem direction_measurable (d : E → ℝ) : Measurable (fun y => direction y d) := by
  apply measurable_of_Ioi
  intro r
  have he : (fun y => direction y d) ⁻¹' Set.Ioi r =
      ⋃ a : E, ⋃ b : E, {y | a ∈ MinimumSet y} ∩ {y | b ∈ MaximumSet y} ∩
        {_y : E → ℝ | r < d a - d b} := by
    ext y
    simp only [Set.mem_preimage,Set.mem_Ioi,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq,
      direction_contrast,contrast]
    constructor
    · exact fun hr => ⟨_,_,⟨(high_spec y d).1,(low_spec y d).1⟩,hr⟩
    rintro ⟨a,b,⟨ha,hb⟩,hr⟩
    linarith [(high_spec y d).2 _ ha,(low_spec y d).2 _ hb]
  rw [he]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
    ((measurable_minimum a).inter (measurable_maximum b)).inter (MeasurableSet.const _)

theorem fan_score_measurable (z d : E → ℝ) : Measurable (score z d) :=
  (measurable_radius.mul (direction_measurable d)).comp (measurable_center z)

theorem fan_score_integrable (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) (z d : E → ℝ) :
    Integrable (score z d) law ∧ Integrable (fun y => score z d y ^ 2) law := by
  have hm : MeasurePreserving (fun y => y-z) law (law.map fun y => y-z) := ⟨measurable_center z,rfl⟩
  have h2' := shifted_moment law h2 z
  have h (y : E → ℝ) : |score z d y| ≤ Radius (y-z) * Radius d := by
    rw [score,abs_mul,abs_of_nonneg (radius_nn _)]
    exact mul_le_mul_of_nonneg_left (direction_bound _ _) (radius_nn _)
  constructor
  · apply ((hm.integrable_comp_of_integrable (integral_radius _ h2')).mul_const
      (Radius d)).mono' (fan_score_measurable z d).aestronglyMeasurable
    exact Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact h y
  apply ((hm.integrable_comp_of_integrable h2').mul_const (Radius d ^ 2)).mono'
    ((fan_score_measurable z d).pow_const 2).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
  convert pow_le_pow_left₀ (abs_nonneg _) (h y) 2 using 1
  exact (mul_pow _ _ 2).symm

theorem score_pieces (z y : E → ℝ) : affinePieces (fun d => score z d y) := by
  intro d u v t hu hv he
  simp only [score,direction_on hv,direction_on hu,direction_contrast,contrast,he]
  ring

theorem finite_pieces (weight : I → ℝ) (data : I → E → ℝ) (z : E → ℝ) :
    affinePieces (finiteScore weight data z) := by
  intro d u v t hu hv he
  simp only [finiteScore,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h : score z v (data i) = score z d (data i) +
      t * (score z u (data i) - score z d (data i)) := score_pieces _ _ _ _ _ _ hu hv he
  rw [h]
  ring

theorem Proofs.finite_tests (weight : I → ℝ) (data : I → E → ℝ) {C : Finset (Facet E)}
    {z d : E → ℝ} (hd : tangent C z d) (hu : unit d) :
    ∃ u, elementary u ∧ tangent C z u ∧ finiteScore weight data z u ≤ finiteScore weight data z d := by
  obtain ⟨u,he,hc,h⟩ := (finite_pieces weight data z).elementary_le hu
  exact ⟨u,he,hc.tangent hd,h⟩

theorem score_norm {d : E → ℝ} (hr : 0 < Radius d) (z y : E → ℝ) :
    score z d y = Radius d * score z (normalizeDir d) y := by
  simp only [score,direction_on (normalize_coarser hr),direction_contrast,contrast,normalizeDir]
  field_simp
  ring

theorem finite_norm {d : E → ℝ} (hr : 0 < Radius d) (weight : I → ℝ)
    (data : I → E → ℝ) (z : E → ℝ) :
    finiteScore weight data z d = Radius d * finiteScore weight data z (normalizeDir d) := by
  rw [finiteScore,finiteScore,mul_sum]
  exact sum_congr rfl fun i _ => by rw [score_norm hr];ring

end StarStickinessDraft
