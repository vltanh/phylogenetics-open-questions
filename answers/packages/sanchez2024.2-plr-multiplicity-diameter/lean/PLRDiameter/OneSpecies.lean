module

public import PLRDiameter.Main

@[expose] public section

namespace PLRDiameter

open SpeciesShape

theorem tip_species_eq_root {t : GeneTree Gene}
    (ht : t.Reconciled SpeciesShape.tip.leafSet assignment) :
    t.species assignment = [] := by
  cases t with
  | leaf g => simpa [GeneTree.Reconciled, GeneTree.species, leafSet, leaves] using ht
  | node p e ts =>
      simp only [GeneTree.Reconciled] at ht
      obtain ⟨s, hs, hps⟩ := ht.2.2.1
      have hs' : s = [] := by simpa [leafSet, leaves] using hs
      change p = []
      rw [hs'] at hps
      simpa using hps

theorem tip_internal_duplication {t : GeneTree Gene}
    (ht : t.Reconciled SpeciesShape.tip.leafSet assignment) (hi : t.Internal) :
    t.label = .duplication := by
  apply GeneTree.pure_internal_duplication ht hi (s := [])
  intro g hg
  have hs := GeneTree.leaf_species_mem ht hg
  simpa [leafSet, leaves] using hs

theorem tip_directedPath_zero {t u : GeneTree Gene}
    {M : GeneTree Gene → GeneTree Gene}
    (ht : t.Admissible SpeciesShape.tip.leafSet assignment)
    (hu : u.Admissible SpeciesShape.tip.leafSet assignment) (hm : t.Matching u M) :
    directedPath assignment t M = 0 := by
  unfold directedPath
  have hz : (t.internals.map fun v =>
      pathDistance (v.species assignment) ((M v).species assignment)) =
      t.internals.map (fun _ => (0 : ℕ)) := by
    apply List.map_congr_left
    intro v hv
    have hvn := GeneTree.internal_mem_nodes hv
    have hva := GeneTree.reconciled_of_mem_nodes ht.1 hvn
    have hmva := GeneTree.reconciled_of_mem_nodes hu.1 (hm v hvn).1
    simp [tip_species_eq_root hva, tip_species_eq_root hmva, pathDistance, commonPrefix]
  rw [hz]
  simp

theorem tip_directedLabel_zero {t u : GeneTree Gene}
    {M : GeneTree Gene → GeneTree Gene}
    (ht : t.Admissible SpeciesShape.tip.leafSet assignment)
    (hu : u.Admissible SpeciesShape.tip.leafSet assignment) (hm : t.Matching u M) :
    directedLabel t M = 0 := by
  unfold directedLabel
  have hz : (t.internals.map fun v => if v.label = (M v).label then 0 else 1) =
      t.internals.map (fun _ => (0 : ℕ)) := by
    apply List.map_congr_left
    intro v hv
    have hvn := GeneTree.internal_mem_nodes hv
    have hva := GeneTree.reconciled_of_mem_nodes ht.1 hvn
    have hmva := GeneTree.reconciled_of_mem_nodes hu.1 (hm v hvn).1
    have hvl := tip_internal_duplication hva (GeneTree.internal_of_mem_internals hv)
    have hmvl := tip_internal_duplication hmva (GeneTree.matching_internal ht hm hv)
    simp [hvl, hmvl]
  rw [hz]
  simp

/-- Every admissible pair on a one-vertex species tree has both cost
components zero, independently of the gene count or topology. -/
theorem tip_components_zero (c : Path → ℕ) {t u : GeneTree Gene}
    {M N : GeneTree Gene → GeneTree Gene}
    (ht : InSpace .tip c t) (hu : InSpace .tip c u)
    (hm : t.Matching u M) (hn : u.Matching t N) :
    totalPath assignment t u M N = 0 ∧ totalLabel t u M N = 0 := by
  simp only [totalPath, totalLabel, tip_directedPath_zero ht.1 hu.1 hm,
    tip_directedPath_zero hu.1 ht.1 hn, tip_directedLabel_zero ht.1 hu.1 hm,
    tip_directedLabel_zero hu.1 ht.1 hn, Nat.add_zero, and_self]

theorem tip_diameter_value (c : Path → ℕ) (a b : ℝ) :
    diameterValue .tip c a b = 0 := by
  have hk : SpeciesShape.tip.occupied [] c - 1 = 0 := by
    unfold occupied
    split <;> rfl
  simp [diameterValue, hk, J, speciesEdges, speciesNodes, leafSet, leaves, prefixes]

/-- In the one-species case every real weighting has diameter zero. -/
theorem tip_diameter (c : Path → ℕ) (hgenes : SpeciesShape.tip.genes [] c ≠ [])
    (a b : ℝ) : IsDiameter .tip c a b 0 := by
  constructor
  · intro t u M N ht hu hm hn
    obtain ⟨hp, hl⟩ := tip_components_zero c ht hu hm hn
    simp [plrCost, hp, hl]
  · have h := weighted_attainment .tip c hgenes a b
    rw [tip_diameter_value] at h
    exact h

theorem fork_leafSet_card_ge_two (l r : SpeciesShape) :
    2 ≤ (l.fork r).leafSet.card := by
  rw [leafSet, List.toFinset_card_of_nodup (leaves_nodup (l.fork r) [])]
  have hl := List.length_pos_iff.mpr (leaves_nonempty l [false])
  have hr := List.length_pos_iff.mpr (leaves_nonempty r [true])
  simp only [leaves, List.length_append, List.nil_append]
  omega

/-- The sharp formula holds for every finite binary species shape,
including the degenerate one-species shape. -/
theorem weighted_diameter_all_species (S : SpeciesShape) (c : Path → ℕ)
    (hgenes : S.genes [] c ≠ []) (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) :
    IsDiameter S c a b (diameterValue S c a b) := by
  cases S with
  | tip => simpa only [tip_diameter_value] using tip_diameter c hgenes a b
  | fork l r =>
      exact weighted_diameter (l.fork r) c (fork_leafSet_card_ge_two l r) hgenes a b hb hab

theorem alpha_diameter_all_species (S : SpeciesShape) (c : Path → ℕ)
    (hgenes : S.genes [] c ≠ []) (α : ℝ)
    (hlo : (1 : ℝ) / 2 ≤ α) (hhi : α ≤ 1) :
    IsDiameter S c α (1 - α) (diameterValue S c α (1 - α)) := by
  exact weighted_diameter_all_species S c hgenes α (1 - α)
    (sub_nonneg.mpr hhi) (by linarith)

end PLRDiameter
