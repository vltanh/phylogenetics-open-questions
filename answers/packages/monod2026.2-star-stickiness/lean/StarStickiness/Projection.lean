module

public import StarStickiness.Candidate

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter
open scoped BigOperators Topology Classical

variable {I E X : Type*} [Fintype I] [Fintype E] [Nonempty E] [Fintype X] [DecidableEq X]

theorem continuous_radius : Continuous (fun y : E → ℝ => Radius y) := by
  have hh : Continuous (fun y : E → ℝ => ⨆ e, y e) := by
    simp_rw [← sup'_univ_eq_ciSup]
    exact Continuous.finset_sup'_apply (f := fun (e : E) (y : E → ℝ) => y e) univ_nonempty fun e _ => continuous_apply e
  have hl : Continuous (fun y : E → ℝ => ⨅ e, y e) := by
    simp_rw [← inf'_univ_eq_ciInf]
    exact Continuous.finset_inf'_apply (f := fun (e : E) (y : E → ℝ) => y e) univ_nonempty fun e _ => continuous_apply e
  exact hh.sub hl

theorem continuous_loss (weight : I → ℝ) (data : I → E → ℝ) :
    Continuous (SampleLoss weight data) := by
  apply continuous_finsetSum
  intro i _
  have h : Continuous (fun u : E → ℝ => fun e => u e - data i e) :=
    continuous_pi fun e => (continuous_apply e).sub continuous_const
  exact continuous_const.mul ((continuous_radius.comp h).pow 2)

theorem radius_constraints (u : E → ℝ) (d : ℝ) :
    Radius u ≤ d ↔ ∀ e f, u e - u f ≤ d :=
  ⟨fun h e f => (diff_le u e f).trans h,radius_le⟩

variable [Nonempty I]

omit [Fintype E] [Nonempty E] in
theorem envelope_attained (data : I → E → ℝ) (u : E → ℝ) (e : E) :
    ∃ i, envelope data u e = data i e + lo (u - data i) := by
  obtain ⟨i,hi'⟩ := max_ne fun i => data i e + lo (u-data i)
  exact ⟨i,(mem_max.mp hi').symm⟩

omit [Nonempty I] [Fintype E] [Nonempty E] in
theorem envelope_le (data : I → E → ℝ) (u : E → ℝ) (i : I) (e : E) :
    data i e + lo (u-data i) ≤ envelope data u e :=
  le_hi (fun j => data j e + lo (u-data j)) i

omit [Fintype X] in
theorem projection_ultra (data : I → LeafPair X → ℝ) (hu : ∀ i, Ultra (data i))
    (u : LeafPair X → ℝ) : Ultra (projection data u) := by
  intro a b c p q r
  obtain ⟨i,hi'⟩ := envelope_attained data u (pairOf a c q)
  unfold projection
  rcases le_max_iff.mp (hu i a b c p q r) with h|h
  · apply le_max_of_le_left
    linarith [envelope_le data u i (pairOf a b p)]
  apply le_max_of_le_right
  linarith [envelope_le data u i (pairOf b c r)]

theorem projection_box (data : I → E → ℝ) (u : E → ℝ) :
    projection data u ∈ Set.Icc 0 (fun _ => hi fun i => Radius (data i)) := by
  refine ⟨fun e => sub_nonneg.mpr (lo_le _ _),fun e => ?_⟩
  obtain ⟨f,hf⟩ := min_ne (envelope data u)
  obtain ⟨i,hi'⟩ := envelope_attained data u e
  unfold projection
  rw [← mem_min.mp hf,hi']
  exact le_trans (by linarith [envelope_le data u i f,diff_le (data i) e f] :
    _ ≤ Radius (data i)) (le_hi (fun j => Radius (data j)) i)

theorem projection_distance (data : I → E → ℝ) (u : E → ℝ) (i : I) :
    Radius (fun e => projection data u e - data i e) ≤ Radius (fun e => u e - data i e) := by
  apply radius_le
  intro e f
  obtain ⟨j,hj⟩ := envelope_attained data u e
  have h : envelope data u e ≤ u e := by
    have hl := lo_le (u-data j) e
    rw [Pi.sub_apply] at hl
    linarith
  have h' := le_hi (u-data i) e
  rw [Pi.sub_apply] at h'
  change _ ≤ hi (u-data i) - lo (u-data i)
  unfold projection
  linarith [envelope_le data u i f]

theorem projection_loss (weight : I → ℝ) (data : I → E → ℝ) (hw : ∀ i, 0 ≤ weight i)
    (u : E → ℝ) : SampleLoss weight data (projection data u) ≤ SampleLoss weight data u :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (radius_nn _) (projection_distance data u i) 2) (hw i)

theorem Proofs.sample_exists (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i)) :
    ∃ z, Ultra z ∧ z ∈ Set.Icc 0 (fun _ => hi fun i => Radius (data i)) ∧
      ∀ u, SampleLoss weight data z ≤ SampleLoss weight data u := by
  have := inhabited_pairs hn
  obtain ⟨v,_,hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Set.Icc 0 (fun _ : LeafPair X => hi fun i => Radius (data i))).Nonempty from
      ⟨_,projection_box data 0⟩) (continuous_loss weight data).continuousOn
  exact ⟨_,projection_ultra data hu v,projection_box data v,fun u =>
    (projection_loss weight data hw v).trans
      ((hmin (projection_box data u)).trans (projection_loss weight data hw u))⟩

theorem Proofs.qp_certificate (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ) (hw : ∀ i, 0 ≤ weight i)
    (hu : ∀ i, Ultra (data i)) (u : LeafPair X → ℝ) (r : I → ℝ)
    (hc : ∀ i e f, (u e - data i e) - (u f - data i f) ≤ r i)
    (hm : ∀ (v : LeafPair X → ℝ) (s : I → ℝ),
      (∀ i e f, (v e - data i e) - (v f - data i f) ≤ s i) →
        (∑ i, weight i * r i ^ 2) ≤ ∑ i, weight i * s i ^ 2) :
    Ultra (projection data u) ∧ optimal weight data (projection data u) := by
  have := inhabited_pairs hn
  refine ⟨projection_ultra data hu _,fun v _ => ?_⟩
  apply (projection_loss weight data hw u).trans
  refine le_trans ?_ (hm v (fun i => Radius (fun e => v e - data i e))
    (fun i => diff_le _))
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (radius_nn _) (radius_le (hc i)) 2) (hw i)

end StarStickinessDraft
