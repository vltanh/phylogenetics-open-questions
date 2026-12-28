module

public import StarStickiness.Cone

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical

variable {E I X Ω : Type*} [Fintype E] [Nonempty E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

theorem displacement_zeros (weight : I → ℝ) (data : I → E → ℝ) (hw : ∀ i, 0 < weight i)
    {z u : E → ℝ} (hs : 0 ≤ finiteScore weight data z (u-z))
    (he : SampleLoss weight data u = SampleLoss weight data z) (i : I) :
    Radius (u-data i) = Radius (z-data i) ∧ score z (u-z) (data i) = 0 := by
  have hw' (j : I) := (hw j).le
  have hg := finite_gap weight data hw' u z
  have hq : (∑ j, weight j * (Radius (u-data j) - Radius (z-data j)) ^ 2) = 0 := by
    refine le_antisymm (by linarith) (sum_nonneg fun j _ => mul_nonneg (hw' j) (sq_nonneg _))
  have hr (j : I) : Radius (u-data j) = Radius (z-data j) := by
    have h := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hw' j)
      (sq_nonneg _))).mp hq j (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (hw j).ne'))
  have hnp (j : I) : score z (u-z) (data j) ≤ 0 := by
    have h := pointwise_gap u z (data j)
    rw [lossDelta,hr j] at h
    linarith
  have hzero : finiteScore weight data z (u-z) = 0 := by linarith
  have h' := (sum_eq_zero_iff_of_nonpos (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hw' j)
    (hnp j))).mp hzero i (mem_univ _)
  exact ⟨hr i,(mul_eq_zero.mp h').resolve_left (hw i).ne'⟩

theorem coarser.zero {d u : E → ℝ} (hc : coarser d u) {y z : E → ℝ}
    (h : score z d y = 0) : score z u y = 0 := by
  rw [score,direction_contrast,contrast] at h
  rw [score,direction_on hc]
  rcases mul_eq_zero.mp h with hr|he
  · rw [hr,zero_mul]
  have hh := sub_eq_zero.mp he
  rw [(hc.order hh.le).antisymm (hc.order hh.ge),sub_self,mul_zero]

theorem Proofs.cone_tie (weight : I → ℝ) (data : I → E → ℝ) (hw : ∀ i, 0 < weight i)
    {C : Finset (Facet E)} {z : E → ℝ} (hz : fits C z) (h : coneOptimal C weight data z) :
    (∃ u, fits C u ∧ 0 < Radius (u-z) ∧ SampleLoss weight data u = SampleLoss weight data z) ↔
    (∀ i, data i ∉ atomSet z) ∧ ∃ d, elementary d ∧ tangent C z d ∧ ∀ i, score z d (data i) = 0 := by
  constructor
  · rintro ⟨u,hu,hr,he⟩
    obtain ⟨d,hd,ht,hle⟩ := finite_ray_bound weight data hz hu hr
    have h0 := displacement_zeros weight data hw
      ((mul_nonneg hr.le (along_necessary weight data h ht hd.1)).trans hle) he
    constructor
    · intro i ha
      change Radius (data i-z) = 0 at ha
      have h1 := (h0 i).1
      rw [radius_symm u (data i),radius_agree ha,radius_symm z u,radius_symm z (data i),ha] at h1
      exact hr.ne' h1
    obtain ⟨v,hv,hc,-⟩ := (finite_pieces weight data z).elementary_le (normalize_unit hr)
    have hc' := (normalize_coarser hr).trans hc
    exact ⟨v,hv,hc'.tangent (tangent_segment hz hu),fun i => hc'.zero (h0 i).2⟩
  rintro ⟨ha,d,hd,ht,h0⟩
  exact cone_flat weight data ht hd.1 h0 ha

theorem Proofs.cone_qp (weight : I → ℝ) (data : I → E → ℝ) (hw : ∀ i, 0 ≤ weight i)
    {C : Finset (Facet E)} {z : E → ℝ} :
    coneOptimal C weight data z ↔ ∀ (u : E → ℝ) (r : I → ℝ), fits C u →
      (∀ i e f, (u e-data i e) - (u f-data i f) ≤ r i) →
        SampleLoss weight data z ≤ ∑ i, weight i * r i ^ 2 := by
  constructor
  · intro h u r hu hr
    apply (h u hu).trans
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (radius_nn _) (radius_le (hr i)) 2) (hw i)
  intro h u hu
  exact h u (fun i => Radius (u-data i)) hu (fun i => diff_le _)

end StarStickinessDraft
