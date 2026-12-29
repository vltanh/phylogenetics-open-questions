module

public import NetworkMoments.Histograms
public import NetworkMoments.RowDefs

@[expose] public section

namespace NetworkMoments
open Finset
noncomputable section
variable {I α : Type*} [Fintype I] [DecidableEq I] [DecidableEq α]

theorem marginal_dot (s t : Finset (I → α)) (P : Finset (I × I)) :
    (∑ d ∈ s.image (leftAxis P), (histogram s (leftAxis P) d : ℚ) *
      histogram t (rightAxis P) d) =
    ∑ z ∈ s ×ˢ t, if P ⊆ coincidence z then (1 : ℚ) else 0 := by
  have h (x y : I → α) : leftAxis P x = rightAxis P y ↔ P ⊆ coincidence (x,y) := by
    constructor
    · intro he p hp
      exact mem_filter.mpr ⟨mem_univ _, congrFun he ⟨p,hp⟩⟩
    · intro hs
      funext p
      exact (mem_filter.mp (hs p.property)).2
  simpa only [Finset.sum_product, h, mul_one] using
    (histogram_contraction s t (leftAxis P) (rightAxis P) (fun _ => 1)).symm

theorem exact_coincidences (s t : Finset (I → α)) (P : Finset (I × I)) :
    (histogram (s ×ˢ t) coincidence P : ℚ) =
    (∑ d ∈ s.image (leftAxis P), (histogram s (leftAxis P) d : ℚ) *
      histogram t (rightAxis P) d) -
    ∑ Q ∈ ((s ×ˢ t).image coincidence).filter (fun Q => P ⊂ Q),
      (histogram (s ×ˢ t) coincidence Q : ℚ) := by
  rw [marginal_dot, eq_sub_iff_add_eq]
  let U := s ×ˢ t
  have step (z : (I → α) × (I → α)) :
      (if P ⊆ coincidence z then (1 : ℚ) else 0) =
      (if coincidence z = P then 1 else 0) + (if P ⊂ coincidence z then 1 else 0) := by
    simp only [ssubset_iff_subset_ne]
    by_cases he : coincidence z = P
    · simp [he]
    · simp [Ne.symm he, he]
  simp_rw [step]
  rw [sum_add_distrib, Finset.sum_boole]
  apply congrArg ((histogram U coincidence P : ℚ) + ·)
  rw [Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to
    (g := coincidence) (t := U.image coincidence) (fun x hx => mem_image_of_mem _ hx)]
  apply sum_congr rfl
  intro Q _
  have he (z : (I → α) × (I → α)) (hz : z ∈ U.filter (fun z => coincidence z = Q)) :
      (if P ⊂ coincidence z then (1 : ℚ) else 0) = if P ⊂ Q then 1 else 0 := by
    rw [(mem_filter.mp hz).2]
  rw [Finset.sum_congr rfl he]
  by_cases h : P ⊂ Q <;> simp [h, histogram, U]

end
end NetworkMoments
