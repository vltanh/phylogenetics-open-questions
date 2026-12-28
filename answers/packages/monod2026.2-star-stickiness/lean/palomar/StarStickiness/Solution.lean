module

public import StarStickiness

set_option autoImplicit false

@[expose] public section

namespace StarStickinessDraft

open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Classical

section
variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]
theorem completing_pairs_reduces_slope
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    (w : Finset (LeafPair X)) :
    SampleSlope weight data (ConnectedCompletion w) ≤ SampleSlope weight data w := by
  exact Proofs.completing_pairs_reduces_slope weight data hw hu w

theorem nonunique_star_iff_closed_partition
    (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    (hstar : ∀ u, Ultra u → SampleLoss weight data 0 ≤ SampleLoss weight data u)
    (hnonstar : ∀ i, 0 < weight i → 0 < Radius (data i)) :
    (∃ u, Ultra u ∧ 0 < Radius u ∧ SampleLoss weight data u = SampleLoss weight data 0) ↔
      ∃ w, PartitionSet w ∧ w.Nonempty ∧ w ≠ univ ∧
        ImplicationsClosed weight data w := by
  exact Proofs.nonunique_star_iff_closed_partition hn weight data hw hu hstar hnonstar

theorem positive_star_atom_implies_uniqueness
    (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    (hstar : ∀ u, Ultra u → SampleLoss weight data 0 ≤ SampleLoss weight data u)
    (ha : ∃ i, 0 < weight i ∧ Radius (data i) = 0) :
    ∀ u, Ultra u → 0 < Radius u → SampleLoss weight data 0 < SampleLoss weight data u := by
  exact Proofs.positive_star_atom_implies_uniqueness hn weight data hw hu hstar ha

theorem optimal_iff_active (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    {z : LeafPair X → ℝ} (hz : Ultra z) :
    optimal weight data z ↔ ∀ w, active z w → 0 ≤ SampleSlope weight (centered data z) w := by
  exact Proofs.optimal_iff_active hn weight data hw hu hz

theorem optimal_iff_ambient (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    {z : LeafPair X → ℝ} (hz : Ultra z) :
    optimal weight data z ↔ ∀ u, SampleLoss weight data z ≤ SampleLoss weight data u := by
  exact Proofs.optimal_iff_ambient hn weight data hw hu hz

theorem optimal_iff_allocation (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    {z : LeafPair X → ℝ} (hz : Ultra z) :
    optimal weight data z ↔ PositiveAllocation weight (centered data z) := by
  exact Proofs.optimal_iff_allocation hn weight data hw hu hz

theorem candidate_atom_gap (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    {z : LeafPair X → ℝ} (hz : Ultra z) (h : optimal weight data z)
    (i : I) (ha : Radius (centered data z i) = 0) (u : LeafPair X → ℝ) :
    SampleLoss weight data z + weight i * Radius (u-z) ^ 2 ≤ SampleLoss weight data u := by
  exact Proofs.candidate_atom_gap hn weight data hw hu hz h i ha u

theorem nonunique_candidate (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    {z : LeafPair X → ℝ} (hz : Ultra z) (h : optimal weight data z)
    (hnon : ∀ i, 0 < weight i → 0 < Radius (centered data z i)) :
    (∃ u, Ultra u ∧ 0 < Radius (u-z) ∧ SampleLoss weight data u = SampleLoss weight data z) ↔
      ∃ w, active z w ∧ w.Nonempty ∧ w ≠ univ ∧ ImplicationsClosed weight (centered data z) w := by
  exact Proofs.nonunique_candidate hn weight data hw hu hz h hnon

end
section
variable {I E X : Type*} [Fintype I] [Fintype X] [DecidableEq X]
theorem rooted_star_cut_criterion
    (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i)) :
    (∀ u, Ultra u → SampleLoss weight data 0 ≤ SampleLoss weight data u) ↔
      ∀ w, PartitionSet w → 0 ≤ SampleSlope weight data w := by
  exact Proofs.rooted_star_cut_criterion hn weight data hw hu

theorem optimal_star_iff_balanced_allocation
    (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i)) :
    (∀ u, Ultra u → SampleLoss weight data 0 ≤ SampleLoss weight data u) ↔
      PositiveAllocation weight data := by
  exact Proofs.optimal_star_iff_balanced_allocation hn weight data hw hu

theorem sample_modulus (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    {z : LeafPair X → ℝ} (hz : Ultra z) (d : ℝ) :
    (∀ u, Ultra u → SampleLoss weight data z + 2 * d * Radius (u-z) ≤ SampleLoss weight data u) ↔
    ∀ w, active z w → w.Nonempty → w ≠ univ → d ≤ SampleSlope weight (centered data z) w := by
  exact Proofs.sample_modulus hn weight data hw hu hz d

theorem strict_test (weight : I → ℝ) (data a b : I → LeafPair X → ℝ)
    (h : Balanced weight data a b) (z : LeafPair X → ℝ) :
    (∀ w, active z w → w.Nonempty → w ≠ univ → 0 < SampleSlope weight data w) ↔
      ∀ e, hull z (tightArcs data a b) {e} = univ := by
  exact Proofs.strict_test weight data a b h z

theorem persistent_test (weight : I → ℝ) (data a b : I → LeafPair X → ℝ)
    (h : Balanced weight data a b) (z : LeafPair X → ℝ) :
    (∀ w, active z w → 0 < SampleSlope weight data w ∨
      ∀ i, weight i * Radius (data i) * RayDifference (data i) w = 0) ↔
      ∀ i, 0 < weight i * Radius (data i) →
        (MaximumSet (data i) ∩ hull z (tightArcs data a b) (MinimumSet (data i))).Nonempty := by
  exact Proofs.persistent_test weight data a b h z

end
section
variable {X : Type*} [Fintype X] [DecidableEq X]
theorem exchangeable_ambient_star_margin
    (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsProbabilityMeasure law]
    (hperm : ∀ p : Equiv.Perm X, Measure.map (relabel p) law = law)
    (hu : ∀ᵐ y ∂law, Ultra y)
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    (hR : 0 < ∫ y, Radius y ∂law) (u : LeafPair X → ℝ) :
    PopulationLoss law 0 +
        (∫ y, Radius y ∂law) * Radius u / ((Fintype.card X).choose 2 : ℝ) ≤
      PopulationLoss law u := by
  exact Proofs.exchangeable_ambient_star_margin hn law hperm hu h2 hR u

theorem exchangeable_cut (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ))
    (hperm : ∀ p : Equiv.Perm X, Measure.map (relabel p) law = law)
    (hu : ∀ᵐ y ∂law, Ultra y) (hr : Integrable Radius law)
    (w : Finset (LeafPair X)) (he : w.Nonempty) (hf : w ≠ univ) :
    (∫ y, Radius y ∂law) / ((Fintype.card X).choose 2 : ℝ) ≤ expectedSlope law w := by
  exact Proofs.exchangeable_cut hn law hperm hu hr w he hf

theorem exchangeable_sharp_margin (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsProbabilityMeasure law]
    (hperm : ∀ p : Equiv.Perm X, Measure.map (relabel p) law = law)
    (hu : ∀ᵐ y ∂law, Ultra y)
    (h2 : Integrable (fun y => Radius y ^ 2) law) (u : LeafPair X → ℝ) :
    PopulationLoss law 0 + 2 * (∫ y, Radius y ∂law) * Radius u /
      ((Fintype.card X).choose 2 : ℝ) ≤ PopulationLoss law u := by
  exact Proofs.exchangeable_sharp_margin hn law hperm hu h2 u

theorem population_unique (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsProbabilityMeasure law]
    (hperm : ∀ p : Equiv.Perm X, Measure.map (relabel p) law = law)
    (hu : ∀ᵐ y ∂law, Ultra y)
    (h2 : Integrable (fun y => Radius y ^ 2) law) (u : LeafPair X → ℝ)
    (hr : 0 < Radius u) : PopulationLoss law 0 < PopulationLoss law u := by
  exact Proofs.population_unique hn law hperm hu h2 u hr

theorem exchangeable_partition (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ))
    (hperm : ∀ p : Equiv.Perm X, Measure.map (relabel p) law = law)
    (hu : ∀ᵐ y ∂law, Ultra y) (hr : Integrable Radius law)
    (w : Finset (LeafPair X)) (hp : PartitionSet w) (he : w.Nonempty) (hf : w ≠ univ) :
    (∫ y, Radius y ∂law) / (Fintype.card X : ℝ) ≤ expectedSlope law w := by
  exact Proofs.exchangeable_partition hn law hperm hu hr w hp he hf

theorem exchangeable_rooted_margin (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsFiniteMeasure law]
    (hperm : ∀ p : Equiv.Perm X, Measure.map (relabel p) law = law)
    (hu : ∀ᵐ y ∂law, Ultra y)
    (h2 : Integrable (fun y => Radius y ^ 2) law) {u : LeafPair X → ℝ} (hU : Ultra u) :
    PopulationLoss law 0 + 2 * ((∫ y, Radius y ∂law) / (Fintype.card X : ℝ)) * Radius u ≤
      PopulationLoss law u := by
  exact Proofs.exchangeable_rooted_margin hn law hperm hu h2 hU

theorem ae_rooted_empirical {Ω : Type*} [MeasurableSpace Ω]
    (hn : 3 ≤ Fintype.card X)
    (μ : Measure Ω) (law : Measure (LeafPair X → ℝ))
    (hperm : ∀ p : Equiv.Perm X, Measure.map (relabel p) law = law)
    (hu : ∀ᵐ y ∂law, Ultra y) (hr : Integrable Radius law)
    (data : ℕ → Ω → LeafPair X → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hi' : Pairwise fun i j => IndepFun (data i) (data j) μ)
    (d : ℝ) (hd : d < (∫ y, Radius y ∂law) / (Fintype.card X : ℝ)) :
    ∀ᵐ ω ∂μ, ∀ᶠ m : ℕ in atTop, ∀ u, Ultra u →
      SampleLoss (fun _ : Fin m => (1 : ℝ) / (m : ℝ))
        (fun i : Fin m => data i.val ω) 0 + 2 * d * Radius u ≤
      SampleLoss (fun _ : Fin m => (1 : ℝ) / (m : ℝ))
        (fun i : Fin m => data i.val ω) u := by
  exact Proofs.ae_rooted_empirical hn μ law hperm hu hr data hm hi' d hd

theorem extremal_orbit {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ (y : LeafPair X → ℝ) (w v : Finset (LeafPair X)),
      Ultra y ∧ Radius y = 1 ∧ w.Nonempty ∧ w ≠ univ ∧ v.Nonempty ∧ v ≠ univ ∧ PartitionSet v ∧
      ((Fintype.card X).choose 2 : ℝ) * SampleSlope (fun _ => 1) (fun p => relabel p y) w =
        (Fintype.card (Equiv.Perm X) : ℝ) ∧
      (Fintype.card X : ℝ) * SampleSlope (fun _ => 1) (fun p => relabel p y) v =
        (Fintype.card (Equiv.Perm X) : ℝ) := by
  exact Proofs.extremal_orbit hab hac hbc

end
section
variable {I X : Type*} [Fintype X] [DecidableEq X]
theorem eventual_empirical_star
    (hn : 3 ≤ Fintype.card X) (data : ℕ → LeafPair X → ℝ)
    (hu : ∀ i, Ultra (data i)) (limit : Finset (LeafPair X) → ℝ)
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
  exact Proofs.eventual_empirical_star hn data hu limit hl hc

end
section
variable {I E X : Type*} [Fintype I] [Fintype X] [DecidableEq X] [Nonempty I]
theorem sample_exists (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i)) :
    ∃ z, Ultra z ∧ z ∈ Set.Icc 0 (fun _ => hi fun i => Radius (data i)) ∧
      ∀ u, SampleLoss weight data z ≤ SampleLoss weight data u := by
  exact Proofs.sample_exists hn weight data hw hu

theorem qp_certificate (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ) (hw : ∀ i, 0 ≤ weight i)
    (hu : ∀ i, Ultra (data i)) (u : LeafPair X → ℝ) (r : I → ℝ)
    (hc : ∀ i e f, (u e - data i e) - (u f - data i f) ≤ r i)
    (hm : ∀ (v : LeafPair X → ℝ) (s : I → ℝ),
      (∀ i e f, (v e - data i e) - (v f - data i f) ≤ s i) →
        (∑ i, weight i * r i ^ 2) ≤ ∑ i, weight i * s i ^ 2) :
    Ultra (projection data u) ∧ optimal weight data (projection data u) := by
  exact Proofs.qp_certificate hn weight data hw hu u r hc hm

end
section
variable {E : Type*} [DecidableEq E] [Fintype E] [Nonempty E]
theorem ray_distance (y : E → ℝ) (w : Finset E) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Radius (fun e => ray w t e - y e) =
      Radius y + t * RayDifference y w := by
  exact Proofs.ray_distance y w

end
section
variable {E X I : Type*} [DecidableEq E] [Fintype I] [Fintype E] [Nonempty E]
theorem ray_loss (weight : I → ℝ) (data : I → E → ℝ) (w : Finset E) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, SampleLoss weight data (ray w t) =
      SampleLoss weight data 0 + t * (2 * SampleSlope weight data w +
        t * rayQuadratic weight data w) := by
  exact Proofs.ray_loss weight data w

end
section
variable {E : Type*} [Fintype E] [Nonempty E] [DecidableEq E]
theorem population_derivative (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) (w : Finset E) :
    Tendsto (fun t : ℝ => (PopulationLoss law (ray w t) - PopulationLoss law 0) / t)
      (𝓝[>] 0) (𝓝 (2 * expectedSlope law w)) := by
  exact Proofs.population_derivative law h2 w

theorem law_cut_criterion (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) :
    (∀ u, PopulationLoss law 0 ≤ PopulationLoss law u) ↔
    ∀ w, 0 ≤ expectedSlope law w := by
  exact Proofs.law_cut_criterion law h2

end
section
variable {I E : Type*} [Fintype I] [Fintype E] [Nonempty E] [DecidableEq E]
theorem ambient_star_cut_criterion (weight : I → ℝ) (data : I → E → ℝ)
    (hw : ∀ i, 0 ≤ weight i) :
    (∀ u, SampleLoss weight data 0 ≤ SampleLoss weight data u) ↔
    ∀ w, 0 ≤ SampleSlope weight data w := by
  exact Proofs.ambient_star_cut_criterion weight data hw

end
section
variable {I E X : Type*} [DecidableEq X]
theorem active_iff_ray [Fintype X] {z : LeafPair X → ℝ} (hz : Ultra z) (w : Finset (LeafPair X)) :
    active z w ↔ ∀ᶠ t : ℝ in 𝓝[>] 0, Ultra (z + ray w t) := by
  exact Proofs.active_iff_ray hz w

end
section
variable {I E X : Type*} [Fintype X] [DecidableEq X]
theorem active_zero (w : Finset (LeafPair X)) : active 0 w ↔ PartitionSet w := by
  exact Proofs.active_zero w

theorem law_modulus (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsFiniteMeasure law]
    (hu : ∀ᵐ y ∂law, Ultra y)
    (h2 : Integrable (fun y => Radius y ^ 2) law) {z : LeafPair X → ℝ} (hz : Ultra z) (d : ℝ) :
    (∀ u, Ultra u → PopulationLoss law z + 2 * d * Radius (u-z) ≤ PopulationLoss law u) ↔
    ∀ w, active z w → w.Nonempty → w ≠ univ →
      d ≤ expectedSlope (law.map fun y => y-z) w := by
  exact Proofs.law_modulus hn law hu h2 hz d

end
section
variable {E X : Type*} [Fintype X] [DecidableEq X]
theorem population_criterion (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsFiniteMeasure law]
    (hu : ∀ᵐ y ∂law, Ultra y)
    (h2 : Integrable (fun y => Radius y ^ 2) law) {z : LeafPair X → ℝ} (hz : Ultra z) :
    lawOptimal law z ↔ ∀ w, active z w → 0 ≤ expectedSlope (law.map fun y => y-z) w := by
  exact Proofs.population_criterion hn law hu h2 hz

theorem population_ambient (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsFiniteMeasure law]
    (hu : ∀ᵐ y ∂law, Ultra y)
    (h2 : Integrable (fun y => Radius y ^ 2) law) {z : LeafPair X → ℝ} (hz : Ultra z) :
    lawOptimal law z ↔ ∀ u, PopulationLoss law z ≤ PopulationLoss law u := by
  exact Proofs.population_ambient hn law hu h2 hz

theorem population_nonunique (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsFiniteMeasure law]
    (hu : ∀ᵐ y ∂law, Ultra y)
    (h2 : Integrable (fun y => Radius y ^ 2) law) {z : LeafPair X → ℝ} (hz : Ultra z)
    (h : lawOptimal law z) :
    (∃ u, Ultra u ∧ 0 < Radius (u-z) ∧ PopulationLoss law u = PopulationLoss law z) ↔
      ∃ w, active z w ∧ w.Nonempty ∧ w ≠ univ ∧
        closedUnder (lawArcs (law.map fun y => y-z)) w := by
  exact Proofs.population_nonunique hn law hu h2 hz h

theorem population_test (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsFiniteMeasure law]
    (hu : ∀ᵐ y ∂law, Ultra y)
    (h2 : Integrable (fun y => Radius y ^ 2) law) {z : LeafPair X → ℝ} (hz : Ultra z)
    (h : lawOptimal law z) :
    (∃ u, Ultra u ∧ 0 < Radius (u-z) ∧ PopulationLoss law u = PopulationLoss law z) ↔
      ∃ e, hull z (lawArcs (law.map fun y => y-z)) {e} ≠ univ := by
  exact Proofs.population_test hn law hu h2 hz h

end
section
variable {I X : Type*} [Fintype X] [DecidableEq X] (z : LeafPair X → ℝ)
theorem competitor_test [Fintype I] (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    (hz : Ultra z) (h : optimal weight data z)
    (hnon : ∀ i, 0 < weight i → 0 < Radius (centered data z i)) :
    (∃ u, Ultra u ∧ 0 < Radius (u-z) ∧ SampleLoss weight data u = SampleLoss weight data z) ↔
      ∃ e, hull z (sampleArcs weight (centered data z)) {e} ≠ univ := by
  exact Proofs.competitor_test z hn weight data hw hu hz h hnon

end
section
variable {I E : Type*} [Fintype I] [Fintype E] [DecidableEq E]
theorem tight_cut {weight : I → ℝ} {data a b : I → E → ℝ} (h : Balanced weight data a b)
    (w : Finset E) :
    0 ≤ SampleSlope weight data w ∧
      (SampleSlope weight data w = 0 ↔ closedUnder (tightArcs data a b) w) := by
  exact Proofs.tight_cut h w

end
section
variable {X Ω : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace Ω]
theorem iid_eventual (hn : 3 ≤ Fintype.card X)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : Measure (LeafPair X → ℝ)) [IsFiniteMeasure law]
    (hu : ∀ᵐ y ∂law, Ultra y) (h2 : Integrable (fun y => Radius y ^ 2) law)
    (data : ℕ → Ω → LeafPair X → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : iIndepFun data μ) {z : LeafPair X → ℝ} (hz : Ultra z) :
    (∀ᵐ ω ∂μ, ∀ᶠ m in atTop, empirical (fun i => data i ω) m z) ↔ persistent law z := by
  exact Proofs.iid_eventual hn μ law hu h2 data hm hind hz

theorem iid_unique (hn : 3 ≤ Fintype.card X)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : Measure (LeafPair X → ℝ)) [IsFiniteMeasure law]
    (hu : ∀ᵐ y ∂law, Ultra y) (h2 : Integrable (fun y => Radius y ^ 2) law)
    (data : ℕ → Ω → LeafPair X → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : iIndepFun data μ) {z : LeafPair X → ℝ} (hz : Ultra z) :
    (∀ᵐ ω ∂μ, ∀ᶠ m in atTop, identified (fun i => data i ω) m z) ↔
      persistent law z ∧ (sharp law z ∨ 0 < law (atomSet z)) := by
  exact Proofs.iid_unique hn μ law hu h2 data hm hind hz

end
section
variable {Ω E X : Type*} [MeasurableSpace Ω] [Fintype X] [DecidableEq X]
theorem ae_exchangeable_empirical (hn : 3 ≤ Fintype.card X)
    (μ : Measure Ω) (law : Measure (LeafPair X → ℝ))
    (hperm : ∀ p : Equiv.Perm X, Measure.map (relabel p) law = law)
    (hu : ∀ᵐ y ∂law, Ultra y) (hr : Integrable Radius law)
    (data : ℕ → Ω → LeafPair X → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hi' : Pairwise fun i j => IndepFun (data i) (data j) μ)
    (d : ℝ) (hd : d < (∫ y, Radius y ∂law) / ((Fintype.card X).choose 2 : ℝ)) :
    ∀ᵐ ω ∂μ, ∀ᶠ m : ℕ in atTop, ∀ u,
      SampleLoss (fun _ : Fin m => (1 : ℝ) / (m : ℝ))
        (fun i : Fin m => data i.val ω) 0 + 2 * d * Radius u ≤
      SampleLoss (fun _ : Fin m => (1 : ℝ) / (m : ℝ))
        (fun i : Fin m => data i.val ω) u := by
  exact Proofs.ae_exchangeable_empirical hn μ law hperm hu hr data hm hi' d hd

end
section
variable {E I X Ω : Type*} [Fintype E] [Nonempty E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]
theorem palm_membership (u : LeafPair X → ℝ) : onFan (palmFan X) u ↔ fourPoint u := by
  exact Proofs.palm_membership u

theorem finite_tests (weight : I → ℝ) (data : I → E → ℝ) {C : Finset (Facet E)}
    {z d : E → ℝ} (hd : tangent C z d) (hu : unit d) :
    ∃ u, elementary u ∧ tangent C z u ∧ finiteScore weight data z u ≤ finiteScore weight data z d := by
  exact Proofs.finite_tests weight data hd hu

theorem along_distance (z : E → ℝ) {d : E → ℝ} (hu : unit d) (y : E → ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Radius (along z d t-y) = Radius (y-z) + t * direction (y-z) d := by
  exact Proofs.along_distance z hu y

theorem along_loss (weight : I → ℝ) (data : I → E → ℝ) (z : E → ℝ) {d : E → ℝ}
    (hu : unit d) : ∀ᶠ t : ℝ in 𝓝[>] 0, SampleLoss weight data (along z d t) =
      SampleLoss weight data z + t * (2 * finiteScore weight data z d +
        t * ∑ i, weight i * direction (data i - z) d ^ 2) := by
  exact Proofs.along_loss weight data z hu

theorem cone_criterion (weight : I → ℝ) (data : I → E → ℝ) (hw : ∀ i, 0 ≤ weight i)
    {C : Finset (Facet E)} {z : E → ℝ} (hz : fits C z) :
    coneOptimal C weight data z ↔ ∀ d, elementary d → tangent C z d →
      0 ≤ finiteScore weight data z d := by
  exact Proofs.cone_criterion weight data hw hz

theorem cone_tie (weight : I → ℝ) (data : I → E → ℝ) (hw : ∀ i, 0 < weight i)
    {C : Finset (Facet E)} {z : E → ℝ} (hz : fits C z) (h : coneOptimal C weight data z) :
    (∃ u, fits C u ∧ 0 < Radius (u-z) ∧ SampleLoss weight data u = SampleLoss weight data z) ↔
    (∀ i, data i ∉ atomSet z) ∧ ∃ d, elementary d ∧ tangent C z d ∧ ∀ i, score z d (data i) = 0 := by
  exact Proofs.cone_tie weight data hw hz h

theorem cone_qp (weight : I → ℝ) (data : I → E → ℝ) (hw : ∀ i, 0 ≤ weight i)
    {C : Finset (Facet E)} {z : E → ℝ} :
    coneOptimal C weight data z ↔ ∀ (u : E → ℝ) (r : I → ℝ), fits C u →
      (∀ i e f, (u e-data i e) - (u f-data i f) ≤ r i) →
        SampleLoss weight data z ≤ ∑ i, weight i * r i ^ 2 := by
  exact Proofs.cone_qp weight data hw

theorem cone_sample_exists (C : Finset (Facet E)) (weight : I → ℝ) (data : I → E → ℝ)
    (hw : ∀ i, 0 ≤ weight i) :
    ∃ z, fits C z ∧ coneOptimal C weight data z := by
  exact Proofs.cone_sample_exists C weight data hw

theorem fan_sample_exists {G : Fan E} (hG : G.Nonempty) (weight : I → ℝ)
    (data : I → E → ℝ) (hw : ∀ i, 0 ≤ weight i) :
    ∃ z, onFan G z ∧ ∀ u, onFan G u → SampleLoss weight data z ≤ SampleLoss weight data u := by
  exact Proofs.fan_sample_exists hG weight data hw

theorem candidate_exists [Nonempty I] (C : Finset (Facet E)) (a : E) (weight : I → ℝ)
    (data : I → E → ℝ) (hw : ∀ i, 0 < weight i) :
    ∃ z ∈ candidates C a weight data, fits C z ∧ coneOptimal C weight data z := by
  exact Proofs.candidate_exists C a weight data hw

theorem finite_fan [Nonempty I] (G : Fan E) (a : E) (weight : I → ℝ)
    (data : I → E → ℝ) (hw : ∀ i, 0 < weight i) (v : E → ℝ) :
    (∀ u, onFan G u → SampleLoss weight data v ≤ SampleLoss weight data u) ↔
      ∀ C ∈ G, ∀ u ∈ candidates C a weight data,
        SampleLoss weight data v ≤ SampleLoss weight data u := by
  exact Proofs.finite_fan G a weight data hw v

theorem fan_polyhedra [Nonempty I] (G : Fan E) (a : E) (weight : I → ℝ)
    (data : I → E → ℝ) (hw : ∀ i, 0 < weight i) (u : E → ℝ) :
    (onFan G u ∧ ∀ v, onFan G v → SampleLoss weight data u ≤ SampleLoss weight data v) ↔
      ∃ C ∈ G, fits C u ∧ ∃ z ∈ candidates C a weight data,
        (∀ D ∈ G, ∀ v ∈ candidates D a weight data,
          SampleLoss weight data z ≤ SampleLoss weight data v) ∧
        ∀ i e f, (u e-data i e)-(u f-data i f) ≤ Radius (z-data i) := by
  exact Proofs.fan_polyhedra G a weight data hw u

theorem fan_derivative (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) (z : E → ℝ) {d : E → ℝ} (hd : unit d) :
    Tendsto (fun t : ℝ => (PopulationLoss law (along z d t) - PopulationLoss law z) / t)
      (𝓝[>] 0) (𝓝 (2 * ∫ y, score z d y ∂law)) := by
  exact Proofs.fan_derivative law h2 z hd

theorem cone_law_exists (C : Finset (Facet E)) (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) :
    ∃ z, fits C z ∧ ∀ u, fits C u → PopulationLoss law z ≤ PopulationLoss law u := by
  exact Proofs.cone_law_exists C law h2

theorem fan_law_exists {G : Fan E} (hG : G.Nonempty) (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) :
    ∃ z, onFan G z ∧ ∀ u, onFan G u → PopulationLoss law z ≤ PopulationLoss law u := by
  exact Proofs.fan_law_exists hG law h2

theorem cone_margin (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) (b : ℝ)
    {C : Finset (Facet E)} {z : E → ℝ} (hz : fits C z) :
    (∀ u, fits C u → 2 * b * Radius (u-z) ≤ PopulationLoss law u - PopulationLoss law z) ↔
    ∀ d, elementary d → tangent C z d → b ≤ ∫ y, score z d y ∂law := by
  exact Proofs.cone_margin law h2 b hz

theorem cone_law_criterion (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    {C : Finset (Facet E)} {z : E → ℝ} (hz : fits C z) :
    (∀ u, fits C u → PopulationLoss law z ≤ PopulationLoss law u) ↔
    ∀ d, elementary d → tangent C z d → 0 ≤ ∫ y, score z d y ∂law := by
  exact Proofs.cone_law_criterion law h2 hz

theorem cone_law_tie (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    {C : Finset (Facet E)} {z : E → ℝ} (hz : fits C z)
    (h : ∀ u, fits C u → PopulationLoss law z ≤ PopulationLoss law u) :
    (∃ u, fits C u ∧ 0 < Radius (u-z) ∧ PopulationLoss law u = PopulationLoss law z) ↔
      ∃ d, elementary d ∧ tangent C z d ∧
        ∀ e f, lawArcs (law.map fun y => y-z) e f → d f ≤ d e := by
  exact Proofs.cone_law_tie law h2 hz h

theorem iid_fan_mean (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    (data : ℕ → Ω → E → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : iIndepFun data μ) (G : Fan E) (z : E → ℝ) :
    (∀ᵐ ω ∂μ, ∀ᶠ m in atTop, empiricalMean G (fun i => data i ω) m z) ↔
      fanPersistent G law z := by
  exact Proofs.iid_fan_mean μ law h2 data hm hind G z

theorem iid_fan_unique (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    (data : ℕ → Ω → E → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : iIndepFun data μ) (G : Fan E) (z : E → ℝ) :
    (∀ᵐ ω ∂μ, ∀ᶠ m in atTop, empiricalUnique G (fun i => data i ω) m z) ↔
      fanUnique G law z ∧ signCondition G law z ∧ (allSharp G law z ∨ 0 < law (atomSet z)) := by
  exact Proofs.iid_fan_unique μ law h2 data hm hind G z

theorem perturb_criterion (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    {G : Fan E} {z : E → ℝ} (hz : onFan G z) :
    (fanPerturb G law z ↔ fanUnique G law z ∧ allSharp G law z) ∧
    (fanGrowth G law z ↔ fanUnique G law z ∧ allSharp G law z) := by
  exact Proofs.perturb_criterion law h2 hz

theorem iid_witness (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    (data : ℕ → Ω → E → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : iIndepFun data μ) (G : Fan E) (z : E → ℝ) :
    (∀ᵐ ω ∂μ, ∀ᶠ m in atTop, empiricalMean G (fun i => data i ω) m z) ↔
      coneWitness G law z := by
  exact Proofs.iid_witness μ law h2 data hm hind G z

theorem iid_pull_criterion (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    (data : ℕ → Ω → E → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : iIndepFun data μ) {G : Fan E} {z : E → ℝ} (hz : onFan G z)
    (hp : ∀ d ∈ tests G z, ¬ ∀ᵐ y ∂law, score z d y = 0) :
    (∀ᵐ ω ∂μ, ∀ᶠ m in atTop, empiricalUnique G (fun i => data i ω) m z) ↔
      fanPerturb G law z := by
  exact Proofs.iid_pull_criterion μ law h2 data hm hind hz hp

theorem constant_replacement {G : Fan E} {law : Measure (E → ℝ)} {z : E → ℝ}
    {b : ℝ} (hb : 0 < b) :
    (∀ v, onFan G v → 2 * b * Radius (v-z) ≤ PopulationLoss law v - PopulationLoss law z) ↔
    ∀ (ν ξ : Measure (E → ℝ)) [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ],
      Integrable (fun y => Radius y ^ 2) ν → Integrable (fun y => Radius y ^ 2) ξ →
      ∀ t : ℝ, 0 ≤ t →
        t * ((∫ y, Radius (z-y) ∂ν) + (∫ y, Radius (z-y) ∂ξ)) < b →
        ∀ v, onFan G v → 0 < Radius (v-z) →
          0 < PopulationLoss law v - PopulationLoss law z +
            t * ((PopulationLoss ν v - PopulationLoss ν z) -
              (PopulationLoss ξ v - PopulationLoss ξ z)) := by
  exact Proofs.constant_replacement hb

theorem contamination (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    {G : Fan E} {z : E → ℝ} (hz : onFan G z) :
    fanPerturb G law z ↔ ∃ b : ℝ, 0 < b ∧
      ∀ (ν : Measure (E → ℝ)) [IsProbabilityMeasure ν],
        Integrable (fun y => Radius y ^ 2) ν →
        ∀ t : ℝ, 0 ≤ t → t * (∫ y, Radius (z-y) ∂ν) < b →
          ∀ v, onFan G v → 0 < Radius (v-z) →
            0 < PopulationLoss law v - PopulationLoss law z +
              t * (PopulationLoss ν v - PopulationLoss ν z) := by
  exact Proofs.contamination law h2 hz

theorem tangent_strict (weight : I → ℝ) (data : I → E → ℝ) (C : Finset (Facet E))
    (z : E → ℝ) :
    (∀ d, elementary d → tangent C z d → 0 < finiteScore weight data z d) ↔
      ∀ d, 0 < Radius d → tangent C z d → 0 < finiteScore weight data z d := by
  exact Proofs.tangent_strict weight data C z

theorem tangent_sign (weight : I → ℝ) (data : I → E → ℝ) (C : Finset (Facet E))
    (z : E → ℝ) :
    (∀ d, elementary d → tangent C z d →
      0 < finiteScore weight data z d ∨ ∀ i, score z d (data i) = 0) ↔
    (∀ d, 0 < Radius d → tangent C z d →
      0 < finiteScore weight data z d ∨ ∀ i, score z d (data i) = 0) := by
  exact Proofs.tangent_sign weight data C z

theorem variance_bound (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) {C : Finset (Facet E)} {z : E → ℝ}
    (hz : fits C z) (h : ∀ u, fits C u → PopulationLoss law z ≤ PopulationLoss law u)
    {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ d, elementary d → tangent C z d → b ≤ ∫ y, positivePart z d y ∂law)
    {v : E → ℝ} (hv : fits C v) :
    b^2 * Radius (v-z)^2 ≤ PopulationLoss law v - PopulationLoss law z := by
  exact Proofs.variance_bound law h2 hz h hb hp hv

theorem finite_variance (weight : I → ℝ) (data : I → E → ℝ) (hw : ∀ i, 0 < weight i)
    {C : Finset (Facet E)} {z : E → ℝ} (hz : fits C z) (h : coneOptimal C weight data z) :
    (¬ ∃ v, fits C v ∧ 0 < Radius (v-z) ∧ SampleLoss weight data v = SampleLoss weight data z) ↔
      (∀ d, elementary d → tangent C z d → 0 < ∑ i, weight i * positivePart z d (data i)) := by
  exact Proofs.finite_variance weight data hw hz h

theorem variance_global (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) {G : Fan E} {z : E → ℝ}
    (hu : fanUnique G law z)
    (hp : ∀ d ∈ tests G z, 0 < ∫ y, positivePart z d y ∂law) :
    ∃ k : ℝ, 0 < k ∧ ∀ v, onFan G v →
      k * Radius (v-z)^2 ≤ PopulationLoss law v - PopulationLoss law z := by
  exact Proofs.variance_global law h2 hu hp

theorem exclusion_tests (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) {C : Finset (Facet E)} {z : E → ℝ}
    (h : ∀ u, fits C u → PopulationLoss law z < PopulationLoss law u) :
    ∃ H, (∀ f ∈ H, scoreTest law f) ∧ separates {C} z 0 H := by
  exact Proofs.exclusion_tests law h2 h

theorem sampling_tests (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) {G : Fan E} {z : E → ℝ}
    (hu : fanUnique G law z) {r : ℝ} (hr : 0 ≤ r)
    (hh : allSharp G law z ∨
      (0 < r ∧ ∀ d ∈ tests G z, 0 < ∫ y, positivePart z d y ∂law)) :
    ∃ H, (∀ f ∈ H, scoreTest law f) ∧ separates G z r H := by
  exact Proofs.sampling_tests law h2 hu hr hh

theorem positive_perturbations {G : Fan E} {law : Measure (E → ℝ)} {z : E → ℝ} :
    fanPerturb G law z ↔ ∀ y, onFan G y → ∃ ε : ℝ, 0 < ε ∧ ∀ t, 0 < t → t < ε →
      ∀ v, onFan G v → 0 < Radius (v-z) →
      0 < PopulationLoss law v - PopulationLoss law z + t * lossDelta z v y := by
  exact Proofs.positive_perturbations

theorem palm_translation (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) (z : LeafPair X → ℝ) (hz : fourPoint z)
    (hm : ∀ v, fourPoint v → PopulationLoss law z ≤ PopulationLoss law v)
    (s : ℝ) (hs : 0 < s) :
    ∃ c : LeafPair X → ℝ, Measurable (fun y => y-c) ∧
      (∀ y, Radius (y-(y-c)) = s ∧ (fourPoint (y-c) ↔ fourPoint y)) ∧
      IsProbabilityMeasure (law.map fun y => y-c) ∧
      Integrable (fun y => Radius y ^ 2) (law.map fun y => y-c) ∧ fourPoint (z-c) ∧
      ∀ v, fourPoint v → PopulationLoss (law.map fun y => y-c) (z-c) ≤
        PopulationLoss (law.map fun y => y-c) v := by
  exact Proofs.palm_translation hn law h2 z hz hm s hs

theorem palm_breakdown (hn : 3 ≤ Fintype.card X) (law : Measure (LeafPair X → ℝ))
    (z : LeafPair X → ℝ) (hz : fourPoint z) (r t : ℝ) (hr : 0 ≤ r) (ht : 0 < t) :
    ∃ y v, fourPoint y ∧ fourPoint v ∧ ∀ u, Radius (u-z) ≤ r →
      PopulationLoss law v + t * Radius (v-y)^2 < PopulationLoss law u + t * Radius (u-y)^2 := by
  exact Proofs.palm_breakdown hn law z hz r t hr ht

end
section
variable {E I X Ω : Type*} [Fintype E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]
theorem tests_finite (G : Fan E) (z : E → ℝ) : (tests G z).Finite := by
  exact Proofs.tests_finite G z

theorem candidates_finite (C : Finset (Facet E)) (a : E) (weight : I → ℝ)
    (data : I → E → ℝ) : (candidates C a weight data).Finite := by
  exact Proofs.candidates_finite C a weight data

end
section
variable {E I X Ω : Type*} [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]
theorem sampling_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : Measure (E → ℝ)) (data : ℕ → Ω → E → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : Pairwise fun i j => IndepFun (data i) (data j) μ)
    {G : Fan E} {z : E → ℝ} {r : ℝ} {H : Finset ((E → ℝ) → ℝ)}
    (hh : ∀ f ∈ H, scoreTest law f) (hs : separates G z r H) {m : ℕ} (hpos : 0 < m) :
    μ (failure G z r data m) ≤ ENNReal.ofReal (risk law H / m) := by
  exact Proofs.sampling_bound μ law data hm hind hh hs hpos

end

end StarStickinessDraft
