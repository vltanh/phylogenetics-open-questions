module

public import StarStickiness.Margins

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter
open scoped BigOperators Topology Classical

variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]

theorem distances_at_minimum (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i)
    (hstar : ∀ u, Ultra u → SampleLoss weight data 0 ≤ SampleLoss weight data u)
    {u : LeafPair X → ℝ} (hu : Ultra u)
    (he : SampleLoss weight data u ≤ SampleLoss weight data 0)
    (i : I) (hi' : 0 < weight i) :
    Radius (fun e => u e - data i e) = Radius (data i) := by
  have := inhabited_pairs hn
  have h := linear_lower weight data 0 Ultra (fun _ h => ultra_clip h)
    (fun _ h _ => partition_cuts weight data hstar _ (low_partition h)) u hu
  rw [zero_mul] at h
  exact same_distances _ _ hw u h he i hi'

theorem minimum_closed (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i)
    (hstar : ∀ u, Ultra u → SampleLoss weight data 0 ≤ SampleLoss weight data u)
    {u : LeafPair X → ℝ} (hu : Ultra u)
    (he : SampleLoss weight data u ≤ SampleLoss weight data 0) :
    ImplicationsClosed weight data (MinimumSet u) := by
  have := inhabited_pairs hn
  rintro i hi' _ ⟨b,hb⟩ a ha
  have h := diff_le (fun e => u e - data i e) a b
  rw [distances_at_minimum hn weight data hw hstar hu he i hi',
    mem_min.mp ha,mem_max.mp (mem_inter.mp hb).1,
    mem_min.mp (mem_inter.mp hb).2, radius_eq (data i)] at h
  exact mem_min.mpr ((show u a ≤ lo u by linarith).antisymm (lo_le _ _))

theorem closed_nonincrease (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i)
    (hnonstar : ∀ i, 0 < weight i → 0 < Radius (data i))
    (w : Finset (LeafPair X)) (hc : ImplicationsClosed weight data w) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, SampleLoss weight data (ray w t) ≤ SampleLoss weight data 0 := by
  have := inhabited_pairs hn
  filter_upwards [small_positive,eventually_all.mpr (fun i => Proofs.ray_distance (data i) w)]
    with t ht hd
  rw [loss_zero]
  apply sum_le_sum
  intro i _
  rcases (hw i).eq_or_lt with he|hi'
  · rw [← he,zero_mul,zero_mul]
  have hdiff : RayDifference (data i) w ≤ 0 := by
    unfold RayDifference
    split
    · rename_i hf
      rw [ite_eq_left (hc i hi' (hnonstar i hi') hf)]
      simp
    split <;> simp
  have hle : Radius (fun e => ray w t e - data i e) ≤ Radius (data i) := by
    rw [hd i]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le hdiff)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (radius_nn _) hle _) hi'.le

theorem closed_segment (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i)
    (hstar : ∀ u, Ultra u → SampleLoss weight data 0 ≤ SampleLoss weight data u)
    (hnonstar : ∀ i, 0 < weight i → 0 < Radius (data i))
    (w : Finset (LeafPair X)) (hp : PartitionSet w) (hc : ImplicationsClosed weight data w) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, SampleLoss weight data (ray w t) = SampleLoss weight data 0 := by
  filter_upwards [small_positive,closed_nonincrease hn weight data hw hnonstar w hc] with t ht hle
  exact hle.antisymm (hstar _ (ultra_ray hp ht.le))

theorem Proofs.nonunique_star_iff_closed_partition
    (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (_hu : ∀ i, Ultra (data i))
    (hstar : ∀ u, Ultra u → SampleLoss weight data 0 ≤ SampleLoss weight data u)
    (hnonstar : ∀ i, 0 < weight i → 0 < Radius (data i)) :
    (∃ u, Ultra u ∧ 0 < Radius u ∧ SampleLoss weight data u = SampleLoss weight data 0) ↔
      ∃ w, PartitionSet w ∧ w.Nonempty ∧ w ≠ univ ∧
        ImplicationsClosed weight data w := by
  have := inhabited_pairs hn
  constructor
  · rintro ⟨u,hU,hr,he⟩
    exact ⟨MinimumSet u,low_partition hU,min_ne _,min_proper hr,
      minimum_closed hn weight data hw hstar hU he.le⟩
  rintro ⟨w,hp,he,hf,hc⟩
  obtain ⟨t,ht,ht'⟩ := (small_positive.and (closed_segment hn weight data hw hstar hnonstar w hp hc)).exists
  exact ⟨ray w t,ultra_ray hp ht.le,ray_positive he hf ht,ht'⟩

theorem star_atom_gap (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i)
    (hstar : ∀ u, Ultra u → SampleLoss weight data 0 ≤ SampleLoss weight data u)
    (i : I) (ha : Radius (data i) = 0) (u : LeafPair X → ℝ) (hu : Ultra u) :
    SampleLoss weight data 0 + weight i * Radius u ^ 2 ≤ SampleLoss weight data u := by
  have := inhabited_pairs hn
  have h := linear_lower weight data 0 Ultra (fun _ h => ultra_clip h)
    (fun _ h _ => partition_cuts weight data hstar _ (low_partition h)) u hu
  have hr : weight i * Radius u ^ 2 ≤ remainder weight data u := by
    unfold remainder
    have hle := single_le_sum (f := fun j => weight j *
      (Radius (fun e => u e - data j e) - Radius (data j)) ^ 2)
      (fun j _ => mul_nonneg (hw j) (sq_nonneg _)) (mem_univ i)
    rwa [distance_to_star ha,ha,sub_zero] at hle
  linarith [loss_support weight data hw u]

theorem Proofs.positive_star_atom_implies_uniqueness
    (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (_hu : ∀ i, Ultra (data i))
    (hstar : ∀ u, Ultra u → SampleLoss weight data 0 ≤ SampleLoss weight data u)
    (ha : ∃ i, 0 < weight i ∧ Radius (data i) = 0) :
    ∀ u, Ultra u → 0 < Radius u → SampleLoss weight data 0 < SampleLoss weight data u := by
  obtain ⟨i,hi',hzero⟩ := ha
  intro u hU hr
  have h := star_atom_gap hn weight data hw hstar i hzero u hU
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) h

theorem Proofs.eventual_empirical_star
    (hn : 3 ≤ Fintype.card X) (data : ℕ → LeafPair X → ℝ)
    (_hu : ∀ i, Ultra (data i)) (limit : Finset (LeafPair X) → ℝ)
    (hl : ∀ w, PartitionSet w → w.Nonempty → w ≠ univ → 0 < limit w)
    (hc : ∀ w, PartitionSet w → w.Nonempty → w ≠ univ →
      Filter.Tendsto
        (fun m : ℕ => SampleSlope (fun _ : Fin m => (1 : ℝ) / (m : ℝ))
          (fun i : Fin m => data i.val) w)
        Filter.atTop (nhds (limit w))) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∀ u, Ultra u → 0 < Radius u →
        SampleLoss (fun _ : Fin m => (1 : ℝ) / (m : ℝ))
          (fun i : Fin m => data i.val) 0 <
        SampleLoss (fun _ : Fin m => (1 : ℝ) / (m : ℝ))
          (fun i : Fin m => data i.val) u := by
  have he : ∀ᶠ m : ℕ in atTop, ∀ w, PartitionSet w → w.Nonempty → w ≠ univ →
      0 < SampleSlope (fun _ : Fin m => (1 : ℝ) / (m : ℝ))
        (fun i : Fin m => data i.val) w := by
    apply Filter.eventually_all.mpr
    intro w
    by_cases h : PartitionSet w ∧ w.Nonempty ∧ w ≠ univ
    · obtain ⟨hp,h₀,h₁⟩ := h
      filter_upwards [(hc w hp h₀ h₁).eventually_const_lt (hl w hp h₀ h₁)]
        with m hm _ _ _
      exact hm
    exact Eventually.of_forall fun _ hp h₀ h₁ => False.elim (h ⟨hp,h₀,h₁⟩)
  filter_upwards [he] with m hm
  exact strict_partition hn _ _ (fun _ => by positivity) hm

end StarStickinessDraft
