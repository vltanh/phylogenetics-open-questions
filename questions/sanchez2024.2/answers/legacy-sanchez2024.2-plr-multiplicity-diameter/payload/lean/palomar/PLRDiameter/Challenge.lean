module

public import PLRDiameter.MetricDefs
public import PLRDiameter.HeightDefs
public import PLRDiameter.StructureDefs
public import PLRDiameter.CutoffDefs

@[expose] public section

namespace PLRDiameterChallenge

open PLRDiameter PLRDiameter.SpeciesShape

theorem weighted_diameter (S : SpeciesShape) (c : Path → ℕ)
    (hgenes : S.genes [] c ≠ []) (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) :
    IsDiameter S c a b (diameterValue S c a b) := by
  sorry

theorem alpha_diameter (S : SpeciesShape) (c : Path → ℕ)
    (hgenes : S.genes [] c ≠ []) (α : ℝ)
    (hlo : (1 : ℝ) / 2 ≤ α) (hhi : α ≤ 1) :
    IsDiameter S c α (1 - α) (diameterValue S c α (1 - α)) := by
  sorry

theorem subset_capacity {G : Type} {t : GeneTree G} (h : t.Branching) (p : G → Bool) :
    GeneTree.containedCount p t ≤ (t.leaves.filter p).length - 1 := by
  sorry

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
  sorry

theorem directed_capacity_bounds (S : SpeciesShape) (c : Path → ℕ)
    (hgenes : S.genes [] c ≠ [])
    {t u : GeneTree Gene} {M : GeneTree Gene → GeneTree Gene}
    (ht : InSpace S c t) (hu : InSpace S c u) (hm : t.Matching u M) :
    directedPath assignment t M ≤ J S.leafSet assignment (S.genes [] c) ∧
    directedPath assignment t M + directedLabel t M ≤
      J S.leafSet assignment (S.genes [] c) + (S.occupied [] c - 1) := by
  sorry

theorem symmetric_capacity_bounds (S : SpeciesShape) (c : Path → ℕ)
    (hgenes : S.genes [] c ≠ [])
    {t u : GeneTree Gene} {M N : GeneTree Gene → GeneTree Gene}
    (ht : InSpace S c t) (hu : InSpace S c u)
    (hm : t.Matching u M) (hn : u.Matching t N) :
    totalPath assignment t u M N ≤ 2 * J S.leafSet assignment (S.genes [] c) ∧
    totalPath assignment t u M N + totalLabel t u M N ≤
      2 * J S.leafSet assignment (S.genes [] c) + 2 * (S.occupied [] c - 1) := by
  sorry

theorem binary_simultaneous_attainment (S : SpeciesShape) (c : Path → ℕ)
    (hgenes : S.genes [] c ≠ []) :
    ∃ (t u : GeneTree Gene) (M N : GeneTree Gene → GeneTree Gene),
      t.Binary ∧ u.Binary ∧ t.SameTopology u ∧
      InSpace S c t ∧ InSpace S c u ∧
      t.Matching u M ∧ u.Matching t N ∧
      totalPath assignment t u M N = 2 * J S.leafSet assignment (S.genes [] c) ∧
      totalLabel t u M N = 2 * (S.occupied [] c - 1) := by
  sorry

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
  sorry

theorem weight_regime_sharp (a b : ℝ) (hab : a < b) :
    diameterValue Cutoff.species Cutoff.multiplicity a b <
      plrCost a b assignment Cutoff.first Cutoff.second Cutoff.toSecond Cutoff.toFirst ∧
    ¬ IsDiameter Cutoff.species Cutoff.multiplicity a b
      (diameterValue Cutoff.species Cutoff.multiplicity a b) := by
  sorry

theorem alpha_regime_sharp (α : ℝ) (hα : α < 1 / 2) :
    diameterValue Cutoff.species Cutoff.multiplicity α (1 - α) <
      plrCost α (1 - α) assignment Cutoff.first Cutoff.second Cutoff.toSecond Cutoff.toFirst ∧
    ¬ IsDiameter Cutoff.species Cutoff.multiplicity α (1 - α)
      (diameterValue Cutoff.species Cutoff.multiplicity α (1 - α)) := by
  sorry

theorem single_species_diameter (c : Path → ℕ)
    (hgenes : SpeciesShape.tip.genes [] c ≠ []) (a b : ℝ) :
    IsDiameter .tip c a b 0 := by
  sorry

theorem postorder_capacity (S : SpeciesShape) (c : Path → ℕ) :
    J S.leafSet assignment (S.genes [] c) = S.belowCapacity [] c := by
  sorry

theorem postorder_support (S : SpeciesShape) (p : Path) (c : Path → ℕ) :
    (represented assignment (S.genes p c)).card = S.occupied p c := by
  sorry


theorem fixed_total_diameter_max (S : SpeciesShape) (m : Nat) (hm : 0 < m)
    (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) :
    (∀ c : Path → Nat, S.total [] c = m →
      diameterValue S c a b ≤ 2 * a * ((m - 1 : Nat) : ℝ) * (S.height : ℝ)) ∧
    ∃ c : Path → Nat, S.total [] c = m ∧
      diameterValue S c a b = 2 * a * ((m - 1 : Nat) : ℝ) * (S.height : ℝ) ∧
      IsDiameter S c a b (2 * a * ((m - 1 : Nat) : ℝ) * (S.height : ℝ)) := by
  sorry

theorem fixed_sizes_diameter_max (n m : Nat) (hn : 0 < n) (hm : 0 < m)
    (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) :
    (∀ (S : SpeciesShape) (c : Path → Nat), S.leafSet.card = n → S.total [] c = m →
      diameterValue S c a b ≤ 2 * a * ((m - 1 : Nat) : ℝ) * ((n - 1 : Nat) : ℝ)) ∧
    ∃ (S : SpeciesShape) (c : Path → Nat), S.leafSet.card = n ∧ S.total [] c = m ∧
      diameterValue S c a b = 2 * a * ((m - 1 : Nat) : ℝ) * ((n - 1 : Nat) : ℝ) ∧
      IsDiameter S c a b (2 * a * ((m - 1 : Nat) : ℝ) * ((n - 1 : Nat) : ℝ)) := by
  sorry

end PLRDiameterChallenge
