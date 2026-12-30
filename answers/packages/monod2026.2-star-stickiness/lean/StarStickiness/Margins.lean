module

public import StarStickiness.Layers

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter
open scoped BigOperators Topology Classical

variable {I E X : Type*} [Fintype I] [Fintype E] [Nonempty E]

def remainder (weight : I → ℝ) (data : I → E → ℝ) (u : E → ℝ) : ℝ :=
  ∑ i, weight i * (Radius (fun e => u e - data i e) - Radius (data i)) ^ 2

theorem loss_support (weight : I → ℝ) (data : I → E → ℝ) (hw : ∀ i, 0 ≤ weight i)
    (u : E → ℝ) :
    SampleLoss weight data 0 + 2 * linearTerm weight data u + remainder weight data u ≤
      SampleLoss weight data u := by
  rw [loss_zero]
  unfold SampleLoss linearTerm remainder
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left (distance_support (data i) u)
    (mul_nonneg (hw i) (radius_nn (data i)))
  linarith

omit [Fintype E] [Nonempty E] in
theorem rem_nonneg (weight : I → ℝ) (data : I → E → ℝ) (hw : ∀ i, 0 ≤ weight i)
    (u : E → ℝ) : 0 ≤ remainder weight data u :=
  sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

theorem same_distances (weight : I → ℝ) (data : I → E → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (u : E → ℝ)
    (h : 0 ≤ linearTerm weight data u) (he : SampleLoss weight data u ≤ SampleLoss weight data 0)
    (i : I) (hi' : 0 < weight i) :
    Radius (fun e => u e - data i e) = Radius (data i) := by
  have hr : remainder weight data u = 0 := by
    linarith [loss_support weight data hw u,rem_nonneg weight data hw u]
  unfold remainder at hr
  have hh := (sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hw j) (sq_nonneg _))).mp hr i (mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_left hi'.ne'))

theorem margin_of_linear (weight : I → ℝ) (data : I → E → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (u : E → ℝ) (d : ℝ)
    (h : d * Radius u ≤ linearTerm weight data u) :
    SampleLoss weight data 0 + 2 * d * Radius u ≤ SampleLoss weight data u := by
  linarith [loss_support weight data hw u,rem_nonneg weight data hw u]

variable [DecidableEq E]

theorem ambient_linear (weight : I → ℝ) (data : I → E → ℝ) (d : ℝ)
    (hc : ∀ w, w.Nonempty → w ≠ univ → d ≤ SampleSlope weight data w) (u : E → ℝ) :
    d * Radius u ≤ linearTerm weight data u :=
  linear_lower weight data d (fun _ => True) (fun _ _ _ => trivial)
    (fun v _ hv => hc _ (min_ne v) (min_proper hv)) u trivial

theorem ambient_margin (weight : I → ℝ) (data : I → E → ℝ) (hw : ∀ i, 0 ≤ weight i)
    (d : ℝ) (hc : ∀ w, w.Nonempty → w ≠ univ → d ≤ SampleSlope weight data w)
    (u : E → ℝ) :
    SampleLoss weight data 0 + 2 * d * Radius u ≤ SampleLoss weight data u :=
  margin_of_linear weight data hw u d (ambient_linear weight data d hc u)

theorem Proofs.ambient_star_cut_criterion (weight : I → ℝ) (data : I → E → ℝ)
    (hw : ∀ i, 0 ≤ weight i) :
    (∀ u, SampleLoss weight data 0 ≤ SampleLoss weight data u) ↔
    ∀ w, 0 ≤ SampleSlope weight data w := by
  constructor
  · exact fun h w => ray_necessary weight data w fun _ _ => h _
  intro h u
  simpa using ambient_margin weight data hw 0 (fun w _ _ => h w) u

variable [Fintype X] [DecidableEq X]

omit [Fintype X] in
theorem ultra_clip {u : LeafPair X → ℝ} (hu : Ultra u) (c : ℝ) : Ultra (clip c u) := by
  intro a b d hab had hbd
  unfold clip
  have h := max_le_max_left c (hu a b d hab had hbd)
  exact h.trans <| max_le (le_max_of_le_left (le_max_left _ _))
    (max_le (le_max_of_le_left (le_max_right _ _)) (le_max_of_le_right (le_max_right _ _)))

theorem rooted_margin (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ) (hw : ∀ i, 0 ≤ weight i) (d : ℝ)
    (hc : ∀ w, PartitionSet w → w.Nonempty → w ≠ univ → d ≤ SampleSlope weight data w)
    (u : LeafPair X → ℝ) (hu : Ultra u) :
    SampleLoss weight data 0 + 2 * d * Radius u ≤ SampleLoss weight data u := by
  have := inhabited_pairs hn
  apply margin_of_linear _ _ hw _ d
  exact linear_lower weight data d Ultra (fun _ h => ultra_clip h)
    (fun v hv h => hc _ (low_partition hv) (min_ne v) (min_proper h)) u hu

theorem partition_cuts (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hstar : ∀ u, Ultra u → SampleLoss weight data 0 ≤ SampleLoss weight data u)
    (w : Finset (LeafPair X)) (hw : PartitionSet w) : 0 ≤ SampleSlope weight data w := by
  by_cases hn : Nonempty (LeafPair X)
  · exact ray_necessary weight data w fun _ ht => hstar _ (ultra_ray hw ht.le)
  have hr (y : LeafPair X → ℝ) : Radius y = 0 := by
    have h : Set.range y = ∅ := by
      ext a
      exact iff_of_false (by rintro ⟨e,_⟩;exact hn ⟨e⟩) (Set.notMem_empty _)
    simp [Radius,h]
  simp [SampleSlope,hr]

theorem rooted_ambient (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ) (hw : ∀ i, 0 ≤ weight i)
    (hu : ∀ i, Ultra (data i)) :
    (∀ u, Ultra u → SampleLoss weight data 0 ≤ SampleLoss weight data u) ↔
      ∀ u, SampleLoss weight data 0 ≤ SampleLoss weight data u := by
  have := inhabited_pairs hn
  refine ⟨fun h => (Proofs.ambient_star_cut_criterion weight data hw).mpr fun w => ?_,
    fun h u _ => h u⟩
  exact (partition_cuts weight data h _ (completion_partition w)).trans
    (Proofs.completing_pairs_reduces_slope weight data hw hu w)

theorem Proofs.rooted_star_cut_criterion
    (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i)) :
    (∀ u, Ultra u → SampleLoss weight data 0 ≤ SampleLoss weight data u) ↔
      ∀ w, PartitionSet w → 0 ≤ SampleSlope weight data w := by
  have := inhabited_pairs hn
  refine ⟨partition_cuts weight data, fun h => ?_⟩
  rw [rooted_ambient hn weight data hw hu,Proofs.ambient_star_cut_criterion weight data hw]
  exact fun w => (h _ (completion_partition w)).trans
    (Proofs.completing_pairs_reduces_slope weight data hw hu w)

theorem strict_partition (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ) (hw : ∀ i, 0 ≤ weight i)
    (hc : ∀ w, PartitionSet w → w.Nonempty → w ≠ univ → 0 < SampleSlope weight data w)
    (u : LeafPair X → ℝ) (hu : Ultra u) (hr : 0 < Radius u) :
    SampleLoss weight data 0 < SampleLoss weight data u := by
  have := inhabited_pairs hn
  let cuts := univ.filter (fun w : Finset (LeafPair X) => PartitionSet w ∧ w.Nonempty ∧ w ≠ univ)
  have hne : cuts.Nonempty :=
    ⟨MinimumSet u,mem_filter.mpr ⟨mem_univ _,low_partition hu,min_ne _,min_proper hr⟩⟩
  obtain ⟨w,hw',hm⟩ := exists_min_image cuts (SampleSlope weight data) hne
  obtain ⟨hp,he,hf⟩ := (mem_filter.mp hw').2
  have hd := hc w hp he hf
  apply lt_of_lt_of_le _ (rooted_margin hn weight data hw _
    (fun v p e f => hm v (mem_filter.mpr ⟨mem_univ _,p,e,f⟩)) u hu)
  exact lt_add_of_pos_right _ (by positivity)

end StarStickinessDraft
