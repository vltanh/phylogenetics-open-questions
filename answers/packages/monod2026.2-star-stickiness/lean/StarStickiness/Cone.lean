module

public import StarStickiness.FanRay

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical

variable {E I X Ω : Type*} [Fintype E] [Nonempty E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

theorem radius_comparison (u z y : E → ℝ) :
    |Radius (u-y) - Radius (z-y)| ≤ Radius (u-z) := by
  apply abs_le.mpr
  have h := radius_triangle z u y
  rw [radius_symm z u] at h
  exact ⟨by linarith,by linarith [radius_triangle u z y]⟩

theorem radius_agree {u z : E → ℝ} (h : Radius (u-z) = 0) (y : E → ℝ) :
    Radius (u-y) = Radius (z-y) := by
  have hh := radius_comparison u z y
  rw [h,abs_nonpos_iff] at hh
  exact sub_eq_zero.mp hh

theorem sample_agree {u z : E → ℝ} (h : Radius (u-z) = 0) (weight : I → ℝ) (data : I → E → ℝ) :
    SampleLoss weight data u = SampleLoss weight data z :=
  sum_congr rfl fun i _ => congrArg (fun r : ℝ => weight i * r ^ 2) (radius_agree h (data i))

theorem pointwise_gap (u z y : E → ℝ) :
    2 * score z (u-z) y + (Radius (u-y) - Radius (z-y)) ^ 2 ≤ lossDelta z u y := by
  have h := gap_pointwise (u-z) (y-z)
  have he : (fun e => (u-z) e - (y-z) e) = u-y := by ext; simp
  simp only [gapAt,squareAt,linearAt,he] at h
  rw [lossDelta,radius_symm z y,score,direction_contrast]
  linarith

theorem finite_gap (weight : I → ℝ) (data : I → E → ℝ) (hw : ∀ i, 0 ≤ weight i) (u z : E → ℝ) :
    2 * finiteScore weight data z (u-z) +
      (∑ i, weight i * (Radius (u-data i) - Radius (z-data i)) ^ 2) ≤
    SampleLoss weight data u - SampleLoss weight data z := by
  unfold finiteScore SampleLoss
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left (pointwise_gap u z (data i)) (hw i)
  unfold lossDelta at h
  change _ ≤ weight i * Radius (u-data i) ^ 2 - weight i * Radius (z-data i) ^ 2
  linarith

theorem finite_ray_bound (weight : I → ℝ) (data : I → E → ℝ)
    {C : Finset (Facet E)} {z u : E → ℝ} (hz : fits C z) (hu : fits C u)
    (hr : 0 < Radius (u-z)) :
    ∃ d, elementary d ∧ tangent C z d ∧
      Radius (u-z) * finiteScore weight data z d ≤ finiteScore weight data z (u-z) := by
  obtain ⟨d,he,ht,h⟩ := Proofs.finite_tests weight data
    ((normalize_coarser hr).tangent (tangent_segment hz hu)) (normalize_unit hr)
  exact ⟨d,he,ht,(mul_le_mul_of_nonneg_left h hr.le).trans_eq (finite_norm hr weight data z).symm⟩

theorem Proofs.cone_criterion (weight : I → ℝ) (data : I → E → ℝ) (hw : ∀ i, 0 ≤ weight i)
    {C : Finset (Facet E)} {z : E → ℝ} (hz : fits C z) :
    coneOptimal C weight data z ↔ ∀ d, elementary d → tangent C z d →
      0 ≤ finiteScore weight data z d := by
  constructor
  · exact fun h _ he ht => along_necessary weight data h ht he.1
  intro h u hu
  rcases (radius_nn (u-z)).eq_or_lt with he|hr
  · exact (sample_agree he.symm weight data).ge
  obtain ⟨d,he,ht,hle⟩ := finite_ray_bound weight data hz hu hr
  have hl := (mul_nonneg hr.le (h d he ht)).trans hle
  have hq : 0 ≤ ∑ i, weight i * (Radius (u-data i) - Radius (z-data i)) ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  linarith [finite_gap weight data hw u z]

theorem cone_strict (weight : I → ℝ) (data : I → E → ℝ) (hw : ∀ i, 0 ≤ weight i)
    {C : Finset (Facet E)} {z : E → ℝ} (hz : fits C z)
    (h : ∀ d, elementary d → tangent C z d → 0 < finiteScore weight data z d)
    {u : E → ℝ} (hu : fits C u) (hr : 0 < Radius (u-z)) :
    SampleLoss weight data z < SampleLoss weight data u := by
  obtain ⟨d,he,ht,hle⟩ := finite_ray_bound weight data hz hu hr
  have hl := (mul_pos hr (h d he ht)).trans_le hle
  have hq : 0 ≤ ∑ i, weight i * (Radius (u-data i) - Radius (z-data i)) ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  linarith [finite_gap weight data hw u z]

theorem cone_atom (weight : I → ℝ) (data : I → E → ℝ) (hw : ∀ i, 0 ≤ weight i)
    {C : Finset (Facet E)} {z : E → ℝ} (hz : fits C z)
    (h : ∀ d, elementary d → tangent C z d → 0 ≤ finiteScore weight data z d)
    (ha : ∃ i, 0 < weight i ∧ data i ∈ atomSet z)
    {u : E → ℝ} (hu : fits C u) (hr : 0 < Radius (u-z)) :
    SampleLoss weight data z < SampleLoss weight data u := by
  obtain ⟨d,he,ht,hle⟩ := finite_ray_bound weight data hz hu hr
  have hl := (mul_nonneg hr.le (h d he ht)).trans hle
  obtain ⟨i,hi',hi⟩ := ha
  change Radius (data i-z) = 0 at hi
  have hv : Radius (u-data i) = Radius (u-z) := by
    rw [radius_symm u (data i),radius_agree hi,radius_symm]
  have hq : 0 < ∑ i, weight i * (Radius (u-data i) - Radius (z-data i)) ^ 2 := by
    refine sum_pos' (fun j _ => mul_nonneg (hw j) (sq_nonneg _)) ⟨i,mem_univ _,?_⟩
    rw [hv,radius_symm z (data i),hi,sub_zero]
    exact mul_pos hi' (pow_pos hr _)
  linarith [finite_gap weight data hw u z]

theorem cone_flat (weight : I → ℝ) (data : I → E → ℝ)
    {C : Finset (Facet E)} {z d : E → ℝ} (ht : tangent C z d) (hu : unit d)
    (h : ∀ i, score z d (data i) = 0) (ha : ∀ i, data i ∉ atomSet z) :
    ∃ u, fits C u ∧ 0 < Radius (u-z) ∧ SampleLoss weight data u = SampleLoss weight data z := by
  have hs (i : I) : direction (data i-z) d = 0 :=
    (mul_eq_zero.mp (h i)).resolve_left (ha i)
  obtain ⟨t,hf,hp,hl⟩ := ((eventually_fits ht).and (small_positive.and
    (Proofs.along_loss weight data z hu))).exists
  exact ⟨_,hf,(along_radius z hu hp.le).symm ▸ hp,by
    simpa [finiteScore,h,hs] using hl⟩

end StarStickinessDraft
