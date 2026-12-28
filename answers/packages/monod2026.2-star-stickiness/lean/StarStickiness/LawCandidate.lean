module

public import StarStickiness.Hull
public import StarStickiness.Law

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter
open scoped BigOperators Topology Classical

open MeasureTheory

variable {E X : Type*} [Fintype E] [Nonempty E] [Fintype X] [DecidableEq X]

omit [Fintype E] [Nonempty E] in
theorem measurable_center (z : E → ℝ) : Measurable (fun y => y - z) :=
  Measurable.of_eval fun e => (measurable_pi_apply e).sub measurable_const

theorem shifted_moment (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) (z : E → ℝ) :
    Integrable (fun y => Radius y ^ 2) (law.map fun y => y - z) := by
  rw [integrable_map_measure (measurable_radius.pow_const 2).aestronglyMeasurable
    (measurable_center z).aemeasurable]
  apply (integral_square law h2 z).congr
  filter_upwards with y
  change Radius (fun e => z e - y e) ^ 2 = Radius (y-z) ^ 2
  rw [show (fun e => z e - y e) = (fun e => -(y-z) e) by ext e; simp,radius_neg]

omit [Nonempty E] in
theorem shift_population (law : Measure (E → ℝ)) (z u : E → ℝ) :
    PopulationLoss (law.map fun y => y-z) u = PopulationLoss law (z+u) := by
  change (∫ y, squareAt u y ∂(law.map fun y => y-z)) = ∫ y, squareAt (z+u) y ∂law
  rw [integral_map (measurable_center z).aemeasurable (measurable_square u).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with y
  unfold squareAt
  rw [show (fun e => u e - (y-z) e) = (fun e => (z+u) e - y e) by
    ext e; simp only [Pi.add_apply,Pi.sub_apply];ring]

omit [Nonempty E] in
theorem center_population (law : Measure (E → ℝ)) (z : E → ℝ) :
    PopulationLoss (law.map fun y => y-z) 0 = PopulationLoss law z := by
  rw [shift_population,add_zero]

theorem feasibleHull_active (z : LeafPair X → ℝ) (w : Finset (LeafPair X)) :
    active z (feasibleHull z w) := (hull_spec z _ w).2.1

theorem feasibleHull_hit [Nonempty (LeafPair X)] (z : LeafPair X → ℝ)
    (w : Finset (LeafPair X)) {y : LeafPair X → ℝ} (hy : Ultra y) :
    (MaximumSet (y-z) ∩ feasibleHull z w).Nonempty ↔ (MaximumSet (y-z) ∩ w).Nonempty := by
  constructor
  · rintro ⟨e,he⟩
    by_contra hn
    have h : w ⊆ (MaximumSet (y-z))ᶜ :=
      fun f hf => mem_compl.mpr fun he' => hn ⟨f,mem_inter.mpr ⟨he',hf⟩⟩
    have hv : feasibleHull z w ⊆ (MaximumSet (y-z))ᶜ :=
      hull_minimal z (fun _ _ => False) (away_max_active hy z) (fun _ _ _ h' => h'.elim) h
    exact mem_compl.mp (hv (mem_inter.mp he).2) (mem_inter.mp he).1
  rintro ⟨e,he⟩
  exact ⟨e,mem_inter.mpr ⟨(mem_inter.mp he).1,(hull_spec z _ _).1 (mem_inter.mp he).2⟩⟩

theorem feasibleHull_cut [Nonempty (LeafPair X)] (z : LeafPair X → ℝ) (w : Finset (LeafPair X))
    {y : LeafPair X → ℝ} (hy : Ultra y) :
    cutValue (feasibleHull z w) (y-z) ≤ cutValue w (y-z) := by
  apply mul_le_mul_of_nonneg_left _ (radius_nn _)
  unfold RayDifference
  rw [if_congr (feasibleHull_hit z w hy) rfl rfl]
  apply sub_le_sub_left
  have hsub : w ⊆ feasibleHull z w := (hull_spec z _ w).1
  split
  · rename_i h
    rw [ite_eq_left (h.trans hsub)]
  split <;> simp

theorem law_hull_slope [Nonempty (LeafPair X)] (law : Measure (LeafPair X → ℝ))
    (hu : ∀ᵐ y ∂law, Ultra y)
    (z : LeafPair X → ℝ) (hr : Integrable Radius (law.map fun y => y-z))
    (w : Finset (LeafPair X)) :
    expectedSlope (law.map fun y => y-z) (feasibleHull z w) ≤
      expectedSlope (law.map fun y => y-z) w := by
  apply integral_mono_ae (integral_cut _ hr _) (integral_cut _ hr _)
  apply (ae_map_iff (measurable_center z).aemeasurable
    (measurableSet_le (measurable_cut _) (measurable_cut _))).mpr
  exact hu.mono fun y hy => feasibleHull_cut z w hy

theorem law_active_necessary (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) {z : LeafPair X → ℝ}
    (hz : Ultra z) (h : lawOptimal law z) (w : Finset (LeafPair X)) (ha : active z w) :
    0 ≤ expectedSlope (law.map fun y => y-z) w := by
  have := inhabited_pairs hn
  apply population_local_necessary _ (shifted_moment law h2 z)
  filter_upwards [(Proofs.active_iff_ray hz w).mp ha] with t ht
  rw [center_population,shift_population]
  exact h _ ht

theorem law_all_cuts (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsFiniteMeasure law]
    (hu : ∀ᵐ y ∂law, Ultra y)
    (h2 : Integrable (fun y => Radius y ^ 2) law) (z : LeafPair X → ℝ)
    (hc : ∀ w, active z w → 0 ≤ expectedSlope (law.map fun y => y-z) w) :
    ∀ w, 0 ≤ expectedSlope (law.map fun y => y-z) w := by
  have := inhabited_pairs hn
  exact fun w => (hc _ (feasibleHull_active z w)).trans (law_hull_slope law hu z
    (integral_radius _ (shifted_moment law h2 z)) w)

theorem Proofs.population_criterion (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsFiniteMeasure law]
    (hu : ∀ᵐ y ∂law, Ultra y)
    (h2 : Integrable (fun y => Radius y ^ 2) law) {z : LeafPair X → ℝ} (hz : Ultra z) :
    lawOptimal law z ↔ ∀ w, active z w → 0 ≤ expectedSlope (law.map fun y => y-z) w := by
  have := inhabited_pairs hn
  refine ⟨law_active_necessary hn law h2 hz,fun h u _ => ?_⟩
  have hh := (Proofs.law_cut_criterion _ (shifted_moment law h2 z)).mpr
    (law_all_cuts hn law hu h2 z h) (u-z)
  rwa [center_population,shift_population,add_sub_cancel] at hh

theorem Proofs.population_ambient (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsFiniteMeasure law]
    (hu : ∀ᵐ y ∂law, Ultra y)
    (h2 : Integrable (fun y => Radius y ^ 2) law) {z : LeafPair X → ℝ} (hz : Ultra z) :
    lawOptimal law z ↔ ∀ u, PopulationLoss law z ≤ PopulationLoss law u := by
  have := inhabited_pairs hn
  refine ⟨fun h u => ?_,fun h u _ => h u⟩
  have hh := (Proofs.law_cut_criterion _ (shifted_moment law h2 z)).mpr
    (law_all_cuts hn law hu h2 z (law_active_necessary hn law h2 hz h)) (u-z)
  rwa [center_population,shift_population,add_sub_cancel] at hh

end StarStickinessDraft
