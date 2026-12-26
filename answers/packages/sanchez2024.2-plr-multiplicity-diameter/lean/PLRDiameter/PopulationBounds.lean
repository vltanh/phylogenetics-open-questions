module

public import PLRDiameter.OneSpecies

@[expose] public section

namespace PLRDiameter

open SpeciesShape

/-- The directed capacity bounds, including the degenerate one-species case. -/
theorem population_directed_bounds (S : SpeciesShape) (c : Path → ℕ)
    (hgenes : S.genes [] c ≠ [])
    {t u : GeneTree Gene} {M : GeneTree Gene → GeneTree Gene}
    (ht : InSpace S c t) (hu : InSpace S c u) (hm : t.Matching u M) :
    directedPath assignment t M ≤ J S.leafSet assignment (S.genes [] c) ∧
    directedPath assignment t M + directedLabel t M ≤
      J S.leafSet assignment (S.genes [] c) + (S.occupied [] c - 1) := by
  cases S with
  | tip =>
      simp only [tip_directedPath_zero ht.1 hu.1 hm,
        tip_directedLabel_zero ht.1 hu.1 hm, Nat.zero_add]
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | fork l r =>
      have hp := directedPath_le_J ht.1 hu.1 hm
      rw [J_perm (l.fork r).leafSet assignment ht.2] at hp
      have hc := directed_combined_le_K (species_leafSet (l.fork r)) ht.1 hu.1 hm
      rw [K_perm (l.fork r).leafSet assignment ht.2,
        K_population (l.fork r) c (fork_leafSet_card_ge_two l r) hgenes] at hc
      exact ⟨hp, hc⟩

/-- Both symmetric capacity bounds hold over the complete fixed population space. -/
theorem population_component_bounds (S : SpeciesShape) (c : Path → ℕ)
    (hgenes : S.genes [] c ≠ [])
    {t u : GeneTree Gene} {M N : GeneTree Gene → GeneTree Gene}
    (ht : InSpace S c t) (hu : InSpace S c u)
    (hm : t.Matching u M) (hn : u.Matching t N) :
    totalPath assignment t u M N ≤ 2 * J S.leafSet assignment (S.genes [] c) ∧
    totalPath assignment t u M N + totalLabel t u M N ≤
      2 * J S.leafSet assignment (S.genes [] c) + 2 * (S.occupied [] c - 1) := by
  obtain ⟨hp, hc⟩ := population_directed_bounds S c hgenes ht hu hm
  obtain ⟨hp', hc'⟩ := population_directed_bounds S c hgenes hu ht hn
  simp only [totalPath, totalLabel]
  omega

end PLRDiameter
