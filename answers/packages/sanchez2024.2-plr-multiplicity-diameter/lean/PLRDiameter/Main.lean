module

public import PLRDiameter.MetricDefs
public import PLRDiameter.PopulationCapacities
public import PLRDiameter.Rootify
public import PLRDiameter.GraftMetrics
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Linarith.Frontend

@[expose] public section

namespace PLRDiameter

open SpeciesShape

theorem geneCount_perm {G : Type} (σ : G → Path) {xs ys : List G}
    (h : xs.Perm ys) (p : Path) : geneCount σ xs p = geneCount σ ys p := by
  exact (List.Perm.filter (fun g => decide (p.IsPrefix (σ g))) h).length_eq

theorem J_perm {G : Type} (S : Finset Path) (σ : G → Path) {xs ys : List G}
    (h : xs.Perm ys) : J S σ xs = J S σ ys := by
  unfold J
  apply Finset.sum_congr rfl
  intro p hp
  simp only [capacity, geneCount_perm σ h p]

theorem K_perm {G : Type} (S : Finset Path) (σ : G → Path) {xs ys : List G}
    (h : xs.Perm ys) : K S σ xs = K S σ ys := by
  unfold K
  rw [h.length_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  simp only [capacity, geneCount_perm σ h p]

theorem K_population (S : SpeciesShape) (c : Path → ℕ)
    (hn : 2 ≤ S.leafSet.card) (hgenes : S.genes [] c ≠ []) :
    K S.leafSet assignment (S.genes [] c) =
      J S.leafSet assignment (S.genes [] c) + (S.occupied [] c - 1) := by
  have hS := species_leafSet S
  obtain ⟨g, hg⟩ := graft_exists hgenes
  have hga : g.Admissible S.leafSet assignment := graft_admissible hg
  have hs : ∀ x ∈ S.genes [] c, assignment x ∈ S.leafSet := by
    intro x hx
    apply GeneTree.leaf_species_mem hga.1
    rw [graft_leaves hg]
    exact hx
  have hk := K_eq_J_add_represented_sub_one hS (root_not_leaf hS hn)
    assignment (S.genes [] c) hgenes hs
  have hpos := represented_pos (σ := assignment) hgenes
  rw [represented_genes_card] at hk hpos
  omega

/-- Both directed bounds are combined before weighting: a path unit can
replace a label unit precisely when its weight is at least as large. -/
theorem directed_weighted_bound (S : SpeciesShape) (c : Path → ℕ)
    (hn : 2 ≤ S.leafSet.card) (hgenes : S.genes [] c ≠ [])
    (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a)
    {t u : GeneTree Gene} {M : GeneTree Gene → GeneTree Gene}
    (ht : InSpace S c t) (hu : InSpace S c u) (hm : t.Matching u M) :
    a * (directedPath assignment t M : ℝ) + b * (directedLabel t M : ℝ) ≤
      a * (J S.leafSet assignment (S.genes [] c) : ℝ) +
        b * ((S.occupied [] c - 1 : ℕ) : ℝ) := by
  have hp := directedPath_le_J ht.1 hu.1 hm
  rw [J_perm S.leafSet assignment ht.2] at hp
  have hc := directed_combined_le_K (species_leafSet S) ht.1 hu.1 hm
  rw [K_perm S.leafSet assignment ht.2, K_population S c hn hgenes] at hc
  have hpr : (directedPath assignment t M : ℝ) ≤
      (J S.leafSet assignment (S.genes [] c) : ℝ) := Nat.cast_le.mpr hp
  have hcr : (directedPath assignment t M : ℝ) + (directedLabel t M : ℝ) ≤
      (J S.leafSet assignment (S.genes [] c) : ℝ) +
        ((S.occupied [] c - 1 : ℕ) : ℝ) := by
    exact_mod_cast hc
  have hpath := mul_le_mul_of_nonneg_left hpr (sub_nonneg.mpr hab)
  have hcombined := mul_le_mul_of_nonneg_left hcr hb
  calc
    a * (directedPath assignment t M : ℝ) + b * (directedLabel t M : ℝ) =
        (a - b) * (directedPath assignment t M : ℝ) +
          b * ((directedPath assignment t M : ℝ) + (directedLabel t M : ℝ)) := by ring1
    _ ≤ (a - b) * (J S.leafSet assignment (S.genes [] c) : ℝ) +
        b * ((J S.leafSet assignment (S.genes [] c) : ℝ) +
          ((S.occupied [] c - 1 : ℕ) : ℝ)) := add_le_add hpath hcombined
    _ = _ := by ring1

theorem weighted_upper_bound (S : SpeciesShape) (c : Path → ℕ)
    (hn : 2 ≤ S.leafSet.card) (hgenes : S.genes [] c ≠ [])
    (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a)
    {t u : GeneTree Gene} {M N : GeneTree Gene → GeneTree Gene}
    (ht : InSpace S c t) (hu : InSpace S c u)
    (hm : t.Matching u M) (hnm : u.Matching t N) :
    plrCost a b assignment t u M N ≤ diameterValue S c a b := by
  have htu := directed_weighted_bound S c hn hgenes a b hb hab ht hu hm
  have hut := directed_weighted_bound S c hn hgenes a b hb hab hu ht hnm
  calc
    plrCost a b assignment t u M N =
        (a * (directedPath assignment t M : ℝ) + b * (directedLabel t M : ℝ)) +
          (a * (directedPath assignment u N : ℝ) + b * (directedLabel u N : ℝ)) := by
      simp only [plrCost, totalPath, totalLabel, Nat.cast_add]
      ring1
    _ ≤ (a * (J S.leafSet assignment (S.genes [] c) : ℝ) +
        b * ((S.occupied [] c - 1 : ℕ) : ℝ)) +
        (a * (J S.leafSet assignment (S.genes [] c) : ℝ) +
        b * ((S.occupied [] c - 1 : ℕ) : ℝ)) := add_le_add htu hut
    _ = diameterValue S c a b := by unfold diameterValue; ring1

/-- A concrete grafted topology and its rootified copy attain both relevant
capacity components simultaneously, with the actual LCA maps in both directions. -/
theorem exists_capacity_pair (S : SpeciesShape) (c : Path → ℕ)
    (hgenes : S.genes [] c ≠ []) :
    ∃ (t u : GeneTree Gene) (M N : GeneTree Gene → GeneTree Gene),
      InSpace S c t ∧ InSpace S c u ∧
      t.Matching u M ∧ u.Matching t N ∧
      totalPath assignment t u M N = 2 * J S.leafSet assignment (S.genes [] c) ∧
      totalLabel t u M N = 2 * (S.occupied [] c - 1) := by
  obtain ⟨g, hg⟩ := graft_exists hgenes
  have hga : g.Admissible S.leafSet assignment := graft_admissible hg
  have hleaves : g.leaves.Perm (S.genes [] c) := by
    rw [graft_leaves hg]
  obtain ⟨hroot, R, hm, hn, hpath, hlabel⟩ :=
    GeneTree.rootify_attainment (species_leafSet S).1 hga
  refine ⟨g, GeneTree.rootify g, GeneTree.rootify, R,
    ⟨hga, hleaves⟩, ⟨hroot, ?_⟩, hm, hn, ?_, ?_⟩
  · simpa using hleaves
  · have hdepth : g.mapDepthSum assignment =
        J S.leafSet assignment (S.genes [] c) := by
      rw [graft_mapDepthSum hg]
      simpa using (J_genes_eq_belowCapacity S c).symm
    simpa only [hdepth] using hpath
  · simpa only [graft_specCount hg] using hlabel

theorem weighted_attainment (S : SpeciesShape) (c : Path → ℕ)
    (hgenes : S.genes [] c ≠ []) (a b : ℝ) :
    ∃ (t u : GeneTree Gene) (M N : GeneTree Gene → GeneTree Gene),
      InSpace S c t ∧ InSpace S c u ∧
      t.Matching u M ∧ u.Matching t N ∧
      plrCost a b assignment t u M N = diameterValue S c a b := by
  obtain ⟨t, u, M, N, ht, hu, hm, hn, hp, hl⟩ := exists_capacity_pair S c hgenes
  refine ⟨t, u, M, N, ht, hu, hm, hn, ?_⟩
  simp only [plrCost, hp, hl, diameterValue, Nat.cast_mul, Nat.cast_ofNat]
  ring1

/-- Exact weighted diameter over all admissible gene topologies on the fixed
population, for arbitrary nonnegative path-dominant weights. -/
theorem weighted_diameter (S : SpeciesShape) (c : Path → ℕ)
    (hn : 2 ≤ S.leafSet.card) (hgenes : S.genes [] c ≠ [])
    (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) :
    IsDiameter S c a b (diameterValue S c a b) := by
  constructor
  · intro t u M N ht hu hm hnm
    exact weighted_upper_bound S c hn hgenes a b hb hab ht hu hm hnm
  · exact weighted_attainment S c hgenes a b

/-- The original normalized PLR weights in the entire interval [1/2,1]. -/
theorem alpha_diameter (S : SpeciesShape) (c : Path → ℕ)
    (hn : 2 ≤ S.leafSet.card) (hgenes : S.genes [] c ≠ [])
    (α : ℝ) (hlo : (1 : ℝ) / 2 ≤ α) (hhi : α ≤ 1) :
    IsDiameter S c α (1 - α) (diameterValue S c α (1 - α)) := by
  exact weighted_diameter S c hn hgenes α (1 - α) (sub_nonneg.mpr hhi) (by linarith)

end PLRDiameter
