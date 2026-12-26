import CherryMRP.Hierarchy

namespace CherryMRP
noncomputable section
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

theorem mrp_lower_bound {X : Finset α} {H : Family α}
    (w : Finset α → ℚ) (hH : IsHierarchy X H) :
    2 * totalWeight X w - matchingNumber (pairs X) w ≤ mrpScore X w H := by
  rw [mrp_score_identity w hH]
  have hh := weight_le_number w (cherries_subset X H) (hierarchy_cherries_matching hH)
  linarith

theorem maximum_matching_tree {X : Finset α} {M : Family α}
    (w : Finset α → ℚ) (hn : 3 ≤ X.card) (hM : MaxMatching (pairs X) w M) :
    IsHierarchy X (starMatching X M) ∧
    mrpScore X w (starMatching X M) = 2 * totalWeight X w - matchingNumber (pairs X) w := by
  have hX : X.Nonempty := Finset.card_pos.mp (by omega)
  have hH := star_matching_hierarchy hX hM.1 hM.2.1
  refine ⟨hH, ?_⟩
  rw [mrp_score_identity w hH, star_matching_cherries hn hM.1, hM.2.2]

/-- A matching gives an actual optimal rooted tree, at unrestricted taxon count. -/
theorem minimum_mrp_score (X : Finset α) (w : Finset α → ℚ) (hn : 3 ≤ X.card) :
    (∃ H, IsHierarchy X H ∧
      mrpScore X w H = 2 * totalWeight X w - matchingNumber (pairs X) w) ∧
    ∀ H, IsHierarchy X H →
      2 * totalWeight X w - matchingNumber (pairs X) w ≤ mrpScore X w H := by
  obtain ⟨M, hM⟩ := exists_max_matching (pairs X) w
  exact ⟨⟨starMatching X M, maximum_matching_tree w hn hM⟩,
    fun H hH => mrp_lower_bound w hH⟩

theorem optimal_iff_value {X : Finset α} {H : Family α}
    (w : Finset α → ℚ) (hn : 3 ≤ X.card) (hH : IsHierarchy X H) :
    Optimal X w H ↔
      mrpScore X w H = 2 * totalWeight X w - matchingNumber (pairs X) w := by
  constructor
  · intro hopt
    obtain ⟨K, hK, hv⟩ := (minimum_mrp_score X w hn).1
    have hle := hopt.2 K hK
    have hge := mrp_lower_bound w hH
    rw [hv] at hle
    exact le_antisymm hle hge
  · intro hv
    refine ⟨hH, ?_⟩
    intro K hK
    rw [hv]
    exact mrp_lower_bound w hK

/-- All optimal topologies, not just one selected optimum. -/
theorem optimizer_characterization {X : Finset α} {H : Family α}
    (w : Finset α → ℚ) (hn : 3 ≤ X.card) (hH : IsHierarchy X H) :
    Optimal X w H ↔ MaxMatching (pairs X) w (cherries X H) := by
  rw [optimal_iff_value w hn hH, mrp_score_identity w hH]
  have hm := hierarchy_cherries_matching hH
  have hs := cherries_subset X H
  simp only [MaxMatching, hs, hm, true_and]
  constructor <;> intro h <;> linarith

/-- Exact constrained cost: both a universal lower bound and a witness. -/
theorem forced_clade_minimum {X C : Finset α} (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (hCX : C ⊆ X) (hc : 2 ≤ C.card)
    (hw : Nonnegative X w) :
    (∃ H, IsHierarchy X H ∧ C ∈ H ∧
      mrpScore X w H = 2 * totalWeight X w - matchingNumber (splitPairs X C) w) ∧
    (∀ H, IsHierarchy X H → C ∈ H →
      2 * totalWeight X w - matchingNumber (splitPairs X C) w ≤ mrpScore X w H) := by
  have hX : X.Nonempty := Finset.card_pos.mp (by omega)
  have hC : C.Nonempty := Finset.card_pos.mp (by omega)
  have lower : ∀ H, IsHierarchy X H → C ∈ H →
      2 * totalWeight X w - matchingNumber (splitPairs X C) w ≤ mrpScore X w H := by
    intro H hH hCH
    rw [mrp_score_identity w hH]
    have hweight := weight_le_number w (clade_cherries_split hH hCH hc)
      (hierarchy_cherries_matching hH)
    linarith
  refine ⟨?_, lower⟩
  obtain ⟨M, hMS, hM, hvM⟩ := exists_max_matching (splitPairs X C) w
  let H := withClade X C M
  have hH : IsHierarchy X H := with_clade_hierarchy hX hC hCX hMS hM
  have hCH : C ∈ H := by simp [H, withClade]
  have hMX := hMS.trans (split_pairs_subset hCX)
  have hsub : M ⊆ cherries X H := matching_subset_with_clade_cherries hMX
  have hup : weight w M ≤ weight w (cherries X H) :=
    weight_mono hsub (fun e he => hw e (cherries_subset X H he))
  have hlo := lower H hH hCH
  refine ⟨H, hH, hCH, ?_⟩
  rw [mrp_score_identity w hH] at hlo ⊢
  rw [hvM] at hup
  linarith

/-- The forcing penalty separates into two induced matching problems. -/
theorem clade_cost_decomposition {X C : Finset α} (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (hCX : C ⊆ X) (hc : 2 ≤ C.card)
    (hw : Nonnegative X w) :
    (∃ H, IsHierarchy X H ∧ C ∈ H ∧
      mrpScore X w H = 2 * totalWeight X w -
        matchingNumber (pairs C) w - matchingNumber (pairs (X \ C)) w) ∧
    (∀ H, IsHierarchy X H → C ∈ H →
      2 * totalWeight X w - matchingNumber (pairs C) w -
        matchingNumber (pairs (X \ C)) w ≤ mrpScore X w H) := by
  have h := forced_clade_minimum w hn hCX hc hw
  rw [split_number] at h
  simpa only [sub_add_eq_sub_sub] using h

theorem clade_possible_iff {X C : Finset α} (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (hCX : C ⊆ X) (hc : 2 ≤ C.card)
    (hw : Nonnegative X w) :
    (∃ H, Optimal X w H ∧ C ∈ H) ↔
      matchingNumber (pairs C) w + matchingNumber (pairs (X \ C)) w =
        matchingNumber (pairs X) w := by
  rw [← split_number]
  constructor
  · rintro ⟨H, hopt, hCH⟩
    have hv := (optimal_iff_value w hn hopt.1).mp hopt
    have hlo := (forced_clade_minimum w hn hCX hc hw).2 H hopt.1 hCH
    have hup := number_mono w (split_pairs_subset hCX)
    linarith
  · intro hv
    obtain ⟨H, hH, hCH, hscore⟩ := (forced_clade_minimum w hn hCX hc hw).1
    refine ⟨H, (optimal_iff_value w hn hH).mpr ?_, hCH⟩
    simpa [hv] using hscore

/-- Excluding a specified pair has the exact graph-edge deletion cost. -/
theorem forbidden_pair_minimum {X e : Finset α} (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (he : e ∈ pairs X) :
    (∃ H, IsHierarchy X H ∧ e ∉ H ∧
      mrpScore X w H = 2 * totalWeight X w - matchingNumber ((pairs X).erase e) w) ∧
    (∀ H, IsHierarchy X H → e ∉ H →
      2 * totalWeight X w - matchingNumber ((pairs X).erase e) w ≤ mrpScore X w H) := by
  have hX : X.Nonempty := Finset.card_pos.mp (by omega)
  have lower : ∀ H, IsHierarchy X H → e ∉ H →
      2 * totalWeight X w - matchingNumber ((pairs X).erase e) w ≤ mrpScore X w H := by
    intro H hH hnH
    have hs : cherries X H ⊆ (pairs X).erase e := by
      intro f hf
      refine Finset.mem_erase.mpr ⟨?_, cherries_subset X H hf⟩
      intro hfe
      subst f
      exact hnH ((cherries_mem he).mp hf)
    have hh := weight_le_number w hs (hierarchy_cherries_matching hH)
    rw [mrp_score_identity w hH]
    linarith
  refine ⟨?_, lower⟩
  obtain ⟨M, hME, hM, hvM⟩ := exists_max_matching ((pairs X).erase e) w
  have hMX : M ⊆ pairs X := hME.trans (Finset.erase_subset _ _)
  have hH := star_matching_hierarchy hX hMX hM
  have hmiss : e ∉ starMatching X M := by
    intro heH
    have hec : e ∈ cherries X (starMatching X M) := (cherries_mem he).mpr heH
    rw [star_matching_cherries hn hMX] at hec
    have : e ∈ (pairs X).erase e := hME hec
    simpa using this
  refine ⟨starMatching X M, hH, hmiss, ?_⟩
  rw [mrp_score_identity w hH, star_matching_cherries hn hMX, hvM]

theorem forced_pair_iff {X e : Finset α} (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (he : e ∈ pairs X) :
    (∀ H, Optimal X w H → e ∈ H) ↔
      matchingNumber ((pairs X).erase e) w < matchingNumber (pairs X) w := by
  constructor
  · intro hforced
    have hle := number_mono w (Finset.erase_subset (pairs X) e)
    by_contra hnlt
    have heq : matchingNumber ((pairs X).erase e) w = matchingNumber (pairs X) w := by
      linarith
    obtain ⟨H, hH, hmiss, hv⟩ := (forbidden_pair_minimum w hn he).1
    have hopt : Optimal X w H := (optimal_iff_value w hn hH).mpr (by simpa [heq] using hv)
    exact hmiss (hforced H hopt)
  · intro hstrict H hopt
    by_contra hmiss
    have hlo := (forbidden_pair_minimum w hn he).2 H hopt.1 hmiss
    have hv := (optimal_iff_value w hn hopt.1).mp hopt
    linarith

/-- No larger proper clade is forced: a coarsest matching witness omits it. -/
theorem larger_clade_not_forced {X C : Finset α} (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (hc : 2 < C.card) (hproper : C ≠ X) :
    ∃ H, Optimal X w H ∧ C ∉ H := by
  obtain ⟨M, hM⟩ := exists_max_matching (pairs X) w
  have hH := maximum_matching_tree w hn hM
  refine ⟨starMatching X M, (optimal_iff_value w hn hH.1).mpr hH.2, ?_⟩
  intro hC
  rcases mem_starMatching.mp hC with hroot | hs | hm
  · exact hproper hroot
  · rcases hs with ⟨x, hx, hxe⟩
    rw [← hxe] at hc
    simp at hc
  · have hcard := hM.2.1.1 C hm
    omega

/-- Exact nontrivial strict consensus of all optimal rooted trees. -/
theorem strict_consensus_characterization {X C : Finset α} (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (hCX : C ⊆ X) (hc : 2 ≤ C.card) (hproper : C ≠ X) :
    (∀ H, Optimal X w H → C ∈ H) ↔
      C.card = 2 ∧
        matchingNumber ((pairs X).erase C) w < matchingNumber (pairs X) w := by
  by_cases htwo : C.card = 2
  · rw [forced_pair_iff w hn (mem_pairs.mpr ⟨hCX, htwo⟩)]
    simp [htwo]
  · have hlarge : 2 < C.card := by omega
    obtain ⟨H, hopt, hmiss⟩ := larger_clade_not_forced w hn hlarge hproper
    constructor
    · intro h; exact False.elim (hmiss (h H hopt))
    · intro h; exact False.elim (htwo h.1)

end
end CherryMRP
