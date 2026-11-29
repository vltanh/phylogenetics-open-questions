module

public import PLRDiameter

@[expose] public section

namespace PLRDiameterChallenge

open PLRDiameter PLRDiameter.SpeciesShape

theorem weighted_diameter (S : SpeciesShape) (c : Path → ℕ)
    (hgenes : S.genes [] c ≠ []) (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) :
    IsDiameter S c a b (diameterValue S c a b) := by
  exact PLRDiameter.weighted_diameter_all_species S c hgenes a b hb hab

theorem alpha_diameter (S : SpeciesShape) (c : Path → ℕ)
    (hgenes : S.genes [] c ≠ []) (α : ℝ)
    (hlo : (1 : ℝ) / 2 ≤ α) (hhi : α ≤ 1) :
    IsDiameter S c α (1 - α) (diameterValue S c α (1 - α)) := by
  exact PLRDiameter.alpha_diameter_all_species S c hgenes α hlo hhi

theorem subset_capacity {G : Type} {t : GeneTree G} (h : t.Branching) (p : G → Bool) :
    GeneTree.containedCount p t ≤ (t.leaves.filter p).length - 1 := by
  exact GeneTree.containedCount_le h p

theorem local_capacity_bounds {G : Type} {S : Finset Path} (hS : Species S) {σ : G → Path}
    {a b : GeneTree G} {M : GeneTree G → GeneTree G}
    (ha : a.Admissible S σ) (hb : b.Admissible S σ) (hm : a.Matching b M)
    {u : GeneTree G} (hu : u ∈ a.internals) :
    pathDistance (u.species σ) ((M u).species σ) ≤
      ((speciesEdges S).filter fun p => u.leaves.all fun g => decide (p.IsPrefix (σ g))).card ∧
    pathDistance (u.species σ) ((M u).species σ) +
      (if u.label = (M u).label then 0 else 1) ≤
      ((internalSpeciesEdges S).filter fun p =>
        u.leaves.all fun g => decide (p.IsPrefix (σ g))).card + 1 := by
  exact ⟨node_path_bound ha hb hm hu, node_combined_bound hS ha hb hm hu⟩

theorem directed_capacity_bounds (S : SpeciesShape) (c : Path → ℕ)
    (hgenes : S.genes [] c ≠ [])
    {t u : GeneTree Gene} {M : GeneTree Gene → GeneTree Gene}
    (ht : InSpace S c t) (hu : InSpace S c u) (hm : t.Matching u M) :
    directedPath assignment t M ≤ J S.leafSet assignment (S.genes [] c) ∧
    directedPath assignment t M + directedLabel t M ≤
      J S.leafSet assignment (S.genes [] c) + (S.occupied [] c - 1) := by
  exact population_directed_bounds S c hgenes ht hu hm

theorem symmetric_capacity_bounds (S : SpeciesShape) (c : Path → ℕ)
    (hgenes : S.genes [] c ≠ [])
    {t u : GeneTree Gene} {M N : GeneTree Gene → GeneTree Gene}
    (ht : InSpace S c t) (hu : InSpace S c u)
    (hm : t.Matching u M) (hn : u.Matching t N) :
    totalPath assignment t u M N ≤ 2 * J S.leafSet assignment (S.genes [] c) ∧
    totalPath assignment t u M N + totalLabel t u M N ≤
      2 * J S.leafSet assignment (S.genes [] c) + 2 * (S.occupied [] c - 1) := by
  exact population_component_bounds S c hgenes ht hu hm hn

theorem binary_simultaneous_attainment (S : SpeciesShape) (c : Path → ℕ)
    (hgenes : S.genes [] c ≠ []) :
    ∃ (t u : GeneTree Gene) (M N : GeneTree Gene → GeneTree Gene),
      t.Binary ∧ u.Binary ∧ t.SameTopology u ∧
      InSpace S c t ∧ InSpace S c u ∧
      t.Matching u M ∧ u.Matching t N ∧
      totalPath assignment t u M N = 2 * J S.leafSet assignment (S.genes [] c) ∧
      totalLabel t u M N = 2 * (S.occupied [] c - 1) := by
  exact exists_structural_capacity_pair S c hgenes

theorem cutoff_certificate  :
    Cutoff.first.Binary ∧ Cutoff.second.Binary ∧
    InSpace Cutoff.species Cutoff.multiplicity Cutoff.first ∧
    InSpace Cutoff.species Cutoff.multiplicity Cutoff.second ∧
    Cutoff.first.Matching Cutoff.second Cutoff.toSecond ∧
    Cutoff.second.Matching Cutoff.first Cutoff.toFirst ∧
    totalPath assignment Cutoff.first Cutoff.second Cutoff.toSecond Cutoff.toFirst = 1 ∧
    totalLabel Cutoff.first Cutoff.second Cutoff.toSecond Cutoff.toFirst = 3 ∧
    J Cutoff.species.leafSet assignment (Cutoff.species.genes [] Cutoff.multiplicity) = 1 ∧
    Cutoff.species.occupied [] Cutoff.multiplicity = 2 := by
  exact ⟨Cutoff.binary.1, Cutoff.binary.2, Cutoff.inputs.1, Cutoff.inputs.2.1,
    Cutoff.inputs.2.2.1, Cutoff.inputs.2.2.2, Cutoff.components.1, Cutoff.components.2,
    Cutoff.capacities.1, Cutoff.capacities.2⟩

theorem weight_regime_sharp (a b : ℝ) (hab : a < b) :
    diameterValue Cutoff.species Cutoff.multiplicity a b <
      plrCost a b assignment Cutoff.first Cutoff.second Cutoff.toSecond Cutoff.toFirst ∧
    ¬ IsDiameter Cutoff.species Cutoff.multiplicity a b
      (diameterValue Cutoff.species Cutoff.multiplicity a b) := by
  exact ⟨Cutoff.below_weight_regime a b hab,
    Cutoff.not_diameter_below_weight_regime a b hab⟩

theorem alpha_regime_sharp (α : ℝ) (hα : α < 1 / 2) :
    diameterValue Cutoff.species Cutoff.multiplicity α (1 - α) <
      plrCost α (1 - α) assignment Cutoff.first Cutoff.second Cutoff.toSecond Cutoff.toFirst ∧
    ¬ IsDiameter Cutoff.species Cutoff.multiplicity α (1 - α)
      (diameterValue Cutoff.species Cutoff.multiplicity α (1 - α)) := by
  exact ⟨Cutoff.below_half α hα, Cutoff.not_diameter_below_half α hα⟩

theorem single_species_diameter (c : Path → ℕ)
    (hgenes : SpeciesShape.tip.genes [] c ≠ []) (a b : ℝ) :
    IsDiameter .tip c a b 0 := by
  exact tip_diameter c hgenes a b

theorem postorder_capacity (S : SpeciesShape) (c : Path → ℕ) :
    J S.leafSet assignment (S.genes [] c) = S.belowCapacity [] c := by
  exact J_genes_eq_belowCapacity S c

theorem postorder_support (S : SpeciesShape) (p : Path) (c : Path → ℕ) :
    (represented assignment (S.genes p c)).card = S.occupied p c := by
  exact represented_genes_card S p c


theorem fixed_total_diameter_max (S : SpeciesShape) (m : Nat) (hm : 0 < m)
    (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) :
    (∀ c : Path → Nat, S.total [] c = m →
      diameterValue S c a b ≤ 2 * a * ((m - 1 : Nat) : ℝ) * (S.height : ℝ)) ∧
    ∃ c : Path → Nat, S.total [] c = m ∧
      diameterValue S c a b = 2 * a * ((m - 1 : Nat) : ℝ) * (S.height : ℝ) ∧
      IsDiameter S c a b (2 * a * ((m - 1 : Nat) : ℝ) * (S.height : ℝ)) := by
  exact PLRDiameter.fixed_total_diameter_max S m hm a b hb hab

theorem fixed_sizes_diameter_max (n m : Nat) (hn : 0 < n) (hm : 0 < m)
    (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) :
    (∀ (S : SpeciesShape) (c : Path → Nat), S.leafSet.card = n → S.total [] c = m →
      diameterValue S c a b ≤ 2 * a * ((m - 1 : Nat) : ℝ) * ((n - 1 : Nat) : ℝ)) ∧
    ∃ (S : SpeciesShape) (c : Path → Nat), S.leafSet.card = n ∧ S.total [] c = m ∧
      diameterValue S c a b = 2 * a * ((m - 1 : Nat) : ℝ) * ((n - 1 : Nat) : ℝ) ∧
      IsDiameter S c a b (2 * a * ((m - 1 : Nat) : ℝ) * ((n - 1 : Nat) : ℝ)) := by
  exact PLRDiameter.fixed_sizes_diameter_max n m hn hm a b hb hab

end PLRDiameterChallenge
