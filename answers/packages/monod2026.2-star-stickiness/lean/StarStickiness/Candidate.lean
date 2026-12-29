module

public import StarStickiness.Active
public import StarStickiness.Flow

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter
open scoped BigOperators Topology Classical

variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]

theorem active_necessary (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    {z : LeafPair X → ℝ} (hz : Ultra z) (h : optimal weight data z)
    {w : Finset (LeafPair X)} (ha : active z w) :
    0 ≤ SampleSlope weight (centered data z) w := by
  have := inhabited_pairs hn
  apply ray_local_necessary
  filter_upwards [(Proofs.active_iff_ray hz w).mp ha] with t ht
  rw [loss_center,loss_shift]
  exact h _ ht

theorem necessary_cuts (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    {z : LeafPair X → ℝ}
    (h : ∀ w, active z w → 0 ≤ SampleSlope weight (centered data z) w)
    (w : Finset (LeafPair X)) : 0 ≤ SampleSlope weight (centered data z) w := by
  have := inhabited_pairs hn
  exact (h _ (enlarge_active data hu z w)).trans (enlarge_slope weight data hw z w)

theorem Proofs.optimal_iff_active (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    {z : LeafPair X → ℝ} (hz : Ultra z) :
    optimal weight data z ↔ ∀ w, active z w → 0 ≤ SampleSlope weight (centered data z) w := by
  have := inhabited_pairs hn
  refine ⟨fun h _ hw' => active_necessary hn weight data hz h hw', fun h u _ => ?_⟩
  have hall := (Proofs.ambient_star_cut_criterion weight _ hw).mpr
    (necessary_cuts hn weight data hw hu h) (u - z)
  rwa [loss_center,loss_shift,add_sub_cancel] at hall

theorem Proofs.optimal_iff_ambient (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    {z : LeafPair X → ℝ} (hz : Ultra z) :
    optimal weight data z ↔ ∀ u, SampleLoss weight data z ≤ SampleLoss weight data u := by
  have := inhabited_pairs hn
  refine ⟨fun h u => ?_, fun h u _ => h u⟩
  have hc := (Proofs.optimal_iff_active hn weight data hw hu hz).mp h
  have hall := (Proofs.ambient_star_cut_criterion weight _ hw).mpr
    (necessary_cuts hn weight data hw hu hc) (u - z)
  rwa [loss_center,loss_shift,add_sub_cancel] at hall

theorem Proofs.optimal_iff_allocation (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    {z : LeafPair X → ℝ} (hz : Ultra z) :
    optimal weight data z ↔ PositiveAllocation weight (centered data z) := by
  have := inhabited_pairs hn
  rw [Proofs.optimal_iff_ambient hn weight data hw hu hz,← allocation_ambient _ _ hw]
  constructor
  · intro h u
    rw [loss_center,loss_shift]
    exact h _
  intro h u
  have hh := h (u - z)
  rwa [loss_center,loss_shift,add_sub_cancel] at hh

theorem linear_at_optimum (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    {z : LeafPair X → ℝ} (hz : Ultra z) (h : optimal weight data z)
    (d : LeafPair X → ℝ) : 0 ≤ @linearTerm _ _ _ _ (inhabited_pairs hn) weight (centered data z) d := by
  have := inhabited_pairs hn
  exact linear_from_allocation _ _ ((Proofs.optimal_iff_allocation hn weight data hw hu hz).mp h) d

theorem Proofs.candidate_atom_gap (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    {z : LeafPair X → ℝ} (hz : Ultra z) (h : optimal weight data z)
    (i : I) (ha : Radius (centered data z i) = 0) (u : LeafPair X → ℝ) :
    SampleLoss weight data z + weight i * Radius (u-z) ^ 2 ≤ SampleLoss weight data u := by
  have := inhabited_pairs hn
  have hl := linear_at_optimum hn weight data hw hu hz h (u-z)
  have hr : weight i * Radius (u-z) ^ 2 ≤ remainder weight (centered data z) (u-z) := by
    unfold remainder
    have hle := single_le_sum (f := fun j => weight j *
      (Radius (fun e => (u-z) e - centered data z j e) - Radius (centered data z j)) ^ 2)
      (fun j _ => mul_nonneg (hw j) (sq_nonneg _)) (mem_univ i)
    rwa [distance_to_star ha,ha,sub_zero] at hle
  have hs := loss_support weight (centered data z) hw (u-z)
  rw [loss_center,loss_shift,add_sub_cancel] at hs
  linarith

theorem competitor_closed (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    {z : LeafPair X → ℝ} (hz : Ultra z) (h : optimal weight data z)
    {u : LeafPair X → ℝ} (he : SampleLoss weight data u = SampleLoss weight data z) :
    ImplicationsClosed weight (centered data z) (MaximumSet (u-z))ᶜ := by
  have := inhabited_pairs hn
  have heq : SampleLoss weight (centered data z) (u-z) ≤ SampleLoss weight (centered data z) 0 := by
    rw [loss_center,loss_shift,add_sub_cancel,he]
  rintro i hi' _ ⟨b,hb⟩ a ha
  have hd := same_distances _ _ hw _ (linear_at_optimum hn weight data hw hu hz h (u-z)) heq i hi'
  have hle := diff_le (fun e => (u-z) e - centered data z i e) a b
  rw [hd,mem_min.mp ha,mem_max.mp (mem_inter.mp hb).1,radius_eq] at hle
  apply mem_compl.mpr
  intro hmax
  apply (mem_compl.mp (mem_inter.mp hb).2)
  rw [mem_max,← mem_max.mp hmax]
  linarith [le_hi (u-z) b,mem_max.mp hmax]

theorem flat_candidate_ray (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ) (hw : ∀ i, 0 ≤ weight i)
    {z : LeafPair X → ℝ} (hz : Ultra z) (h : optimal weight data z)
    (hnon : ∀ i, 0 < weight i → 0 < Radius (centered data z i))
    {w : Finset (LeafPair X)} (ha : active z w) (hc : ImplicationsClosed weight (centered data z) w) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Ultra (z + ray w t) ∧
      SampleLoss weight data (z + ray w t) = SampleLoss weight data z := by
  filter_upwards [(Proofs.active_iff_ray hz w).mp ha,
    closed_nonincrease hn weight (centered data z) hw hnon w hc] with t ht he
  rw [loss_center,loss_shift] at he
  exact ⟨ht,he.antisymm (h _ ht)⟩

theorem Proofs.nonunique_candidate (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    {z : LeafPair X → ℝ} (hz : Ultra z) (h : optimal weight data z)
    (hnon : ∀ i, 0 < weight i → 0 < Radius (centered data z i)) :
    (∃ u, Ultra u ∧ 0 < Radius (u-z) ∧ SampleLoss weight data u = SampleLoss weight data z) ↔
      ∃ w, active z w ∧ w.Nonempty ∧ w ≠ univ ∧ ImplicationsClosed weight (centered data z) w := by
  have := inhabited_pairs hn
  constructor
  · rintro ⟨u,hU,hr,he⟩
    obtain ⟨e,he'⟩ := min_ne (u-z)
    have out : e ∉ MaximumSet (u-z) := fun hh =>
      (sub_pos.mp hr).ne ((mem_min.mp he').symm.trans (mem_max.mp hh))
    exact ⟨(MaximumSet (u-z))ᶜ,away_max_active hU z,⟨e,mem_compl.mpr out⟩,
      (compl_ne_univ_iff_nonempty _).mpr (max_ne _),competitor_closed hn weight data hw hu hz h he⟩
  rintro ⟨w,ha,he,hf,hc⟩
  obtain ⟨t,ht,hU,hf'⟩ := (small_positive.and
    (flat_candidate_ray hn weight data hw hz h hnon ha hc)).exists
  exact ⟨z + ray w t,hU,by rw [add_sub_cancel_left]; exact ray_positive he hf ht,hf'⟩

end StarStickinessDraft
