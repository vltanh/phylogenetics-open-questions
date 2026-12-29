module

public import StarStickiness.LawCandidate

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter
open scoped BigOperators Topology Classical

open MeasureTheory

variable {I E X : Type*} [Fintype I] [Fintype E] [Nonempty E] [DecidableEq E]
  [Fintype X] [DecidableEq X]

theorem ray_radius {w : Finset E} (he : w.Nonempty) (hf : w ≠ univ)
    {t : ℝ} (ht : 0 ≤ t) : Radius (ray w t) = t := by
  obtain ⟨e,h⟩ := he
  obtain ⟨f,-,h'⟩ := not_subset.mp fun h0 => hf (Subset.antisymm (subset_univ _) h0)
  refine (ray_bound w ht).antisymm ?_
  simpa only [ray,ite_eq_left h,ite_eq_right h',zero_sub,neg_neg] using diff_le (ray w t) f e

def clippedBelow (z q : LeafPair X → ℝ) : Prop :=
  ∃ v, active z v ∧ v ≠ univ ∧ (MaximumSet q)ᶜ ⊆ v

theorem stable_clip [Nonempty (LeafPair X)] (z q : LeafPair X → ℝ)
    (h : clippedBelow z q) (c : ℝ) : clippedBelow z (clip c q) := by
  obtain ⟨v,hv,hf,hs⟩ := h
  refine ⟨v,hv,hf,Subset.trans ?_ hs⟩
  intro e he
  apply mem_compl.mpr
  intro hq
  apply mem_compl.mp he
  rw [mem_max]
  exact (hi_eq (fun f => max_le_max_left c ((le_hi q f).trans (mem_max.mp hq).ge))).symm

theorem valid_displacement [Nonempty (LeafPair X)] (z : LeafPair X → ℝ)
    {u : LeafPair X → ℝ} (hu : Ultra u) : clippedBelow z (u-z) :=
  ⟨_,away_max_active hu z,(compl_ne_univ_iff_nonempty _).mpr (max_ne _),Subset.rfl⟩

theorem usable_cut [Nonempty (LeafPair X)] (z q : LeafPair X → ℝ)
    (h : clippedBelow z q) (hr : 0 < Radius q) :
    (feasibleHull z (MinimumSet q)).Nonempty ∧ feasibleHull z (MinimumSet q) ≠ univ := by
  obtain ⟨v,ha,hf,hs⟩ := h
  have hm : MinimumSet q ⊆ v := by
    intro e he
    exact hs (mem_compl.mpr fun hh => (sub_pos.mp hr).ne ((mem_min.mp he).symm.trans (mem_max.mp hh)))
  have hh : feasibleHull z (MinimumSet q) ⊆ v :=
    hull_minimal z _ ha (fun _ _ _ hf' => hf'.elim) hm
  refine ⟨(min_ne q).mono (hull_spec z _ _).1,fun he => hf (Subset.antisymm (subset_univ _) ?_)⟩
  rwa [he] at hh

theorem law_rooted_bound (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsFiniteMeasure law]
    (hu : ∀ᵐ y ∂law, Ultra y)
    (h2 : Integrable (fun y => Radius y ^ 2) law) (z : LeafPair X → ℝ) (d : ℝ)
    (hc : ∀ w, active z w → w.Nonempty → w ≠ univ →
      d ≤ expectedSlope (law.map fun y => y-z) w)
    {u : LeafPair X → ℝ} (hU : Ultra u) :
    PopulationLoss law z + 2 * d * Radius (u-z) ≤ PopulationLoss law u := by
  have := inhabited_pairs hn
  let ν := law.map fun y => y-z
  have h2' := shifted_moment law h2 z
  have hr := integral_radius ν h2'
  have hall (q : LeafPair X → ℝ) (h : clippedBelow z q) (hr' : 0 < Radius q) :
      d ≤ expectedSlope ν (MinimumSet q) := by
    obtain ⟨he,hf⟩ := usable_cut z q h hr'
    exact (hc _ (feasibleHull_active _ _) he hf).trans (law_hull_slope law hu z hr _)
  obtain ⟨hi',hl⟩ := law_linear ν hr d _ (stable_clip z) hall _ (valid_displacement z hU)
  obtain ⟨_,hp,he⟩ := law_gap _ h2' _ hi'
  rw [center_population,shift_population,add_sub_cancel] at he
  linarith [integral_nonneg_of_ae hp]

theorem Proofs.law_modulus (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsFiniteMeasure law]
    (hu : ∀ᵐ y ∂law, Ultra y)
    (h2 : Integrable (fun y => Radius y ^ 2) law) {z : LeafPair X → ℝ} (hz : Ultra z) (d : ℝ) :
    (∀ u, Ultra u → PopulationLoss law z + 2 * d * Radius (u-z) ≤ PopulationLoss law u) ↔
    ∀ w, active z w → w.Nonempty → w ≠ univ →
      d ≤ expectedSlope (law.map fun y => y-z) w := by
  have := inhabited_pairs hn
  refine ⟨fun h w ha he hf => ?_,fun h _ => law_rooted_bound hn law hu h2 z d h⟩
  apply (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp
  apply ge_of_tendsto (Proofs.population_derivative _ (shifted_moment law h2 z) w)
  filter_upwards [small_positive,(Proofs.active_iff_ray hz w).mp ha] with t ht hU
  have hh := h _ hU
  rw [add_sub_cancel_left,ray_radius he hf ht.le] at hh
  rw [center_population,shift_population,le_div_iff₀ ht]
  linarith

theorem Proofs.active_zero (w : Finset (LeafPair X)) : active 0 w ↔ PartitionSet w := by
  rw [partition_iff]
  constructor
  · intro h a b c p q r h1 h2
    by_contra hn
    rcases h a b c p q r (by simp) hn with h'|h'
    · exact h'.2 h1
    exact h'.2 h2
  intro h a b c p q r _ hn
  by_cases h1 : pairOf a b p ∈ w
  · exact Or.inr ⟨rfl,fun h2 => hn (h a b c p q r h1 h2)⟩
  exact Or.inl ⟨rfl,h1⟩


theorem hull_sample_slope [Nonempty (LeafPair X)] (z : LeafPair X → ℝ)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i)) (w : Finset (LeafPair X)) :
    SampleSlope weight (centered data z) (feasibleHull z w) ≤ SampleSlope weight (centered data z) w := by
  apply sum_le_sum
  intro i _
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (feasibleHull_cut z w (hu i)) (hw i)

theorem sample_rooted_bound (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i)) (z : LeafPair X → ℝ) (d : ℝ)
    (hc : ∀ w, active z w → w.Nonempty → w ≠ univ → d ≤ SampleSlope weight (centered data z) w)
    {u : LeafPair X → ℝ} (hU : Ultra u) :
    SampleLoss weight data z + 2 * d * Radius (u-z) ≤ SampleLoss weight data u := by
  have := inhabited_pairs hn
  have hall (q : LeafPair X → ℝ) (h : clippedBelow z q) (hr : 0 < Radius q) :
      d ≤ SampleSlope weight (centered data z) (MinimumSet q) := by
    obtain ⟨he,hf⟩ := usable_cut z q h hr
    exact (hc _ (feasibleHull_active _ _) he hf).trans (hull_sample_slope z weight data hw hu _)
  have hl := linear_lower _ _ d _ (stable_clip z) hall _ (valid_displacement z hU)
  have hh := margin_of_linear _ _ hw _ d hl
  rwa [loss_center,loss_shift,add_sub_cancel] at hh

theorem Proofs.sample_modulus (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    {z : LeafPair X → ℝ} (hz : Ultra z) (d : ℝ) :
    (∀ u, Ultra u → SampleLoss weight data z + 2 * d * Radius (u-z) ≤ SampleLoss weight data u) ↔
    ∀ w, active z w → w.Nonempty → w ≠ univ → d ≤ SampleSlope weight (centered data z) w := by
  have := inhabited_pairs hn
  refine ⟨fun h w ha he hf => ?_,fun h _ => sample_rooted_bound hn weight data hw hu z d h⟩
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  let A := 2 * SampleSlope weight (centered data z) w
  let B := rayQuadratic weight (centered data z) w
  have hl : Tendsto (fun t : ℝ => A + t * B) (𝓝[>] 0) (𝓝 A) := by
    simpa using (tendsto_const_nhds (x := A) (f := 𝓝[>] (0 : ℝ))).add (ht.mul_const B)
  apply (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp
  apply ge_of_tendsto hl
  filter_upwards [small_positive,(Proofs.active_iff_ray hz w).mp ha,Proofs.ray_loss weight (centered data z) w]
    with t hpos hU hl'
  have hh := h _ hU
  rw [add_sub_cancel_left,ray_radius he hf hpos.le] at hh
  rw [loss_center,loss_shift] at hl'
  apply (mul_le_mul_iff_right₀ hpos).mp
  change _ ≤ t * (2 * SampleSlope weight (centered data z) w +
    t * rayQuadratic weight (centered data z) w)
  linarith

end StarStickinessDraft
