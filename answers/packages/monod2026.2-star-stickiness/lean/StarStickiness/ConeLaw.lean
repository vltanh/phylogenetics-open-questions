module

public import StarStickiness.FanExistence

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical

variable {E I X Ω : Type*} [Fintype E] [Nonempty E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

theorem integral_pieces (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) (z : E → ℝ) :
    affinePieces (fun d => ∫ y, score z d y ∂law) := by
  intro d u v t hu hv he
  have hd := (fan_score_integrable law h2 z d).1
  have hi := (fan_score_integrable law h2 z u).1
  have hj : Integrable (fun y => score z u y - score z d y) law := hi.sub hd
  rw [← integral_sub hi hd,← integral_const_mul,← integral_add hd (hj.const_mul t)]
  exact integral_congr_ae (Eventually.of_forall fun y => score_pieces z y d u v t hu hv he)

theorem integral_lower (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    {C : Finset (Facet E)} {z u : E → ℝ} (hz : fits C z) (hu : fits C u)
    (hr : 0 < Radius (u-z)) (b : ℝ)
    (h : ∀ d, elementary d → tangent C z d → b ≤ ∫ y, score z d y ∂law) :
    b * Radius (u-z) ≤ ∫ y, score z (u-z) y ∂law := by
  have ht := (normalize_coarser hr).tangent (tangent_segment hz hu)
  obtain ⟨v,hv,hc,hA⟩ := (integral_pieces law h2 z).elementary_le (normalize_unit hr)
  have hh := mul_le_mul_of_nonneg_left ((h v hv (hc.tangent ht)).trans hA) hr.le
  rw [mul_comm b]
  apply hh.trans_eq
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => (score_norm hr z y).symm)

theorem Proofs.cone_margin (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) (b : ℝ)
    {C : Finset (Facet E)} {z : E → ℝ} (hz : fits C z) :
    (∀ u, fits C u → 2 * b * Radius (u-z) ≤ PopulationLoss law u - PopulationLoss law z) ↔
    ∀ d, elementary d → tangent C z d → b ≤ ∫ y, score z d y ∂law := by
  constructor
  · intro h d he ht
    suffices hh : 2 * b ≤ 2 * ∫ y, score z d y ∂law by linarith
    apply ge_of_tendsto (Proofs.fan_derivative law h2 z he.1)
    filter_upwards [small_positive,eventually_fits ht] with t hp hf
    rw [le_div_iff₀ hp]
    simpa only [along_radius z he.1 hp.le] using h _ hf
  intro h u hu
  rcases (radius_nn (u-z)).eq_or_lt with he|hr
  · rw [← he,population_agree law he.symm,sub_self,mul_zero]
  have hl := integral_lower law h2 hz hu hr b h
  have hi := integral_mono ((fan_score_integrable law h2 z (u-z)).1.const_mul 2)
    (delta_integrable law h2 z u).1 (fun y => (le_add_of_nonneg_right (sq_nonneg _)).trans
      (pointwise_gap u z y))
  rw [integral_const_mul,delta_mean law h2] at hi
  linarith

theorem Proofs.cone_law_criterion (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    {C : Finset (Facet E)} {z : E → ℝ} (hz : fits C z) :
    (∀ u, fits C u → PopulationLoss law z ≤ PopulationLoss law u) ↔
    ∀ d, elementary d → tangent C z d → 0 ≤ ∫ y, score z d y ∂law := by
  simpa only [mul_zero,zero_mul,sub_nonneg] using Proofs.cone_margin law h2 0 hz

end StarStickinessDraft
