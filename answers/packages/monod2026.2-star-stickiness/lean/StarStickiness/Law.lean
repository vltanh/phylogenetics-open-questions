module

public import StarStickiness.Derivative

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter
open scoped BigOperators Topology Classical

open MeasureTheory

variable {E : Type*} [Fintype E] [Nonempty E] [DecidableEq E]

def linearAt (u y : E → ℝ) : ℝ := Radius y * contrast y u

theorem law_linear (law : Measure (E → ℝ)) (hr : Integrable Radius law) (d : ℝ)
    (eligible : (E → ℝ) → Prop) (stable : ∀ u, eligible u → ∀ c, eligible (clip c u))
    (cuts : ∀ u, eligible u → 0 < Radius u → d ≤ expectedSlope law (MinimumSet u))
    (u : E → ℝ) (hu : eligible u) :
    Integrable (linearAt u) law ∧ d * Radius u ≤ ∫ y, linearAt u y ∂law := by
  by_cases h : 0 < Radius u
  · obtain ⟨c,hc⟩ := first_layer h
    obtain ⟨hi',ih⟩ := law_linear law hr d eligible stable cuts (clip c u) (stable u hu c)
    have he : linearAt u = fun y => linearAt (clip c u) y + (c - lo u) * cutValue (MinimumSet u) y := by
      funext y
      unfold linearAt cutValue
      rw [hc.contrast]
      ring
    have hi'' := (integral_cut law hr (MinimumSet u)).const_mul (c-lo u)
    rw [he]
    refine ⟨hi'.add hi'',?_⟩
    have hs := mul_le_mul_of_nonneg_left (cuts _ hu h) (sub_nonneg.mpr hc.lower.le)
    unfold expectedSlope at hs
    rw [hc.radius,integral_add hi' hi'',integral_const_mul]
    linarith
  have hz : Radius u = 0 := (not_lt.mp h).antisymm (radius_nn u)
  have hv (y : E → ℝ) : contrast y u = 0 :=
    sub_eq_zero.mpr (constant_of_radius hz _ _)
  have hl : linearAt u = fun _ => 0 := by ext y; simp [linearAt,hv]
  simp [hl,hz]
termination_by Fintype.card E - (MinimumSet u).card
decreasing_by exact hc.progress

def gapAt (u y : E → ℝ) : ℝ := squareAt u y - (Radius y ^ 2 + 2 * linearAt u y)

omit [DecidableEq E] in
theorem gap_pointwise (u y : E → ℝ) :
    (Radius (fun e => u e - y e) - Radius y)^2 ≤ gapAt u y := by
  have h := mul_le_mul_of_nonneg_left (distance_support y u) (radius_nn y)
  unfold gapAt squareAt linearAt
  linarith

omit [DecidableEq E] in
theorem law_gap (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) (u : E → ℝ)
    (hi' : Integrable (linearAt u) law) :
    Integrable (gapAt u) law ∧ 0 ≤ᵐ[law] gapAt u ∧
      (∫ y, gapAt u y ∂law) =
        PopulationLoss law u - (PopulationLoss law 0 + 2 * ∫ y, linearAt u y ∂law) := by
  refine ⟨(integral_square law h2 u).sub (h2.add (hi'.const_mul 2)),
    Eventually.of_forall (fun y => (sq_nonneg _).trans (gap_pointwise u y)),?_⟩
  unfold gapAt
  have hi'' : Integrable (fun y => Radius y ^ 2 + 2 * linearAt u y) law := h2.add (hi'.const_mul 2)
  rw [integral_sub (integral_square law h2 u) hi'',
    integral_add h2 (hi'.const_mul 2),integral_const_mul,population_zero]
  rfl

theorem law_margin (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) (d : ℝ)
    (cuts : ∀ w, w.Nonempty → w ≠ univ → d ≤ expectedSlope law w)
    (u : E → ℝ) : PopulationLoss law 0 + 2 * d * Radius u ≤ PopulationLoss law u := by
  obtain ⟨hi',hl⟩ := law_linear law (integral_radius law h2) d
    (fun _ => True) (fun _ _ _ => trivial)
    (fun v _ hv => cuts _ (min_ne v) (min_proper hv)) u trivial
  obtain ⟨_,hp,he⟩ := law_gap law h2 u hi'
  linarith [integral_nonneg_of_ae hp]

theorem Proofs.law_cut_criterion (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) :
    (∀ u, PopulationLoss law 0 ≤ PopulationLoss law u) ↔
    ∀ w, 0 ≤ expectedSlope law w := by
  constructor
  · exact fun h w => population_local_necessary law h2 w (Eventually.of_forall fun _ => h _)
  exact fun h u => by simpa using law_margin law h2 0 (fun w _ _ => h w) u

theorem law_tie (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    (h : ∀ u, PopulationLoss law 0 ≤ PopulationLoss law u)
    (u : E → ℝ) (ht : PopulationLoss law u ≤ PopulationLoss law 0) :
    ∀ᵐ y ∂law, Radius (fun e => u e - y e) = Radius y := by
  obtain ⟨hi',hl⟩ := law_linear law (integral_radius law h2) 0
    (fun _ => True) (fun _ _ _ => trivial)
    (fun _ _ _ => (Proofs.law_cut_criterion law h2).mp h _) u trivial
  obtain ⟨hg,hp,he⟩ := law_gap law h2 u hi'
  have hz : (∫ y, gapAt u y ∂law) = 0 := by linarith [integral_nonneg_of_ae hp]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hp hg).mp hz] with y hy
  have he' := gap_pointwise u y
  rw [hy,Pi.zero_apply] at he'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (he'.antisymm (sq_nonneg _)))

end StarStickinessDraft
