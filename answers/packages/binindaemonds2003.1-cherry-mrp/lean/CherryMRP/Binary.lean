import CherryMRP.Main

namespace CherryMRP
noncomputable section
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

/-- Complete a finite hierarchy to a maximal (binary) hierarchy. -/
theorem exists_binary_refinement {X : Finset α} {H : Family α}
    (hH : IsHierarchy X H) :
    ∃ K, BinaryHierarchy X K ∧ H ⊆ K := by
  classical
  let F := X.powerset.powerset.filter fun K => IsHierarchy X K ∧ H ⊆ K
  have hHmem : H ∈ F := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, hH, Finset.Subset.refl _⟩
    intro A hA
    exact Finset.mem_powerset.mpr (hH.2.2.1 A hA).2
  obtain ⟨K, hK, hmax⟩ := Finset.exists_max_image F Finset.card ⟨H, hHmem⟩
  rcases (Finset.mem_filter.mp hK).2 with ⟨hKH, hHK⟩
  refine ⟨K, ⟨hKH, ?_⟩, hHK⟩
  intro J hJ hKJ
  have hJF : J ∈ F := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, hJ, hHK.trans hKJ⟩
    intro A hA
    exact Finset.mem_powerset.mpr (hJ.2.2.1 A hA).2
  exact (Finset.eq_of_subset_of_card_le hKJ (hmax J hJF)).symm

theorem refinement_score_le {X : Finset α} {H K : Family α}
    (w : Finset α → ℚ) (hH : IsHierarchy X H) (hK : IsHierarchy X K)
    (hHK : H ⊆ K) (hw : Nonnegative X w) : mrpScore X w K ≤ mrpScore X w H := by
  have hsub : cherries X H ⊆ cherries X K := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heX, heH⟩
    exact Finset.mem_filter.mpr ⟨heX, hHK heH⟩
  have hh := weight_mono hsub (fun e he => hw e (cherries_subset X K he))
  rw [mrp_score_identity w hH, mrp_score_identity w hK]
  linarith

theorem optimal_refinement {X : Finset α} {H K : Family α}
    (w : Finset α → ℚ) (hopt : Optimal X w H) (hK : IsHierarchy X K)
    (hHK : H ⊆ K) (hw : Nonnegative X w) : Optimal X w K := by
  refine ⟨hK, ?_⟩
  intro J hJ
  exact (refinement_score_le w hopt.1 hK hHK hw).trans (hopt.2 J hJ)

theorem binary_optimal_of_optimal {X : Finset α} {H : Family α}
    {w : Finset α → ℚ} (hopt : Optimal X w H) (hbin : BinaryHierarchy X H) :
    BinaryOptimal X w H :=
  ⟨hbin, fun K hK => hopt.2 K hK.1⟩

theorem binary_optimal_iff {X : Finset α} {H : Family α}
    (w : Finset α → ℚ) (hn : 3 ≤ X.card) (hw : Nonnegative X w)
    (hbin : BinaryHierarchy X H) : BinaryOptimal X w H ↔ Optimal X w H := by
  constructor
  · intro hbopt
    obtain ⟨K, hK, hval⟩ := (minimum_mrp_score X w hn).1
    have hkopt : Optimal X w K := (optimal_iff_value w hn hK).mpr hval
    obtain ⟨J, hJ, hKJ⟩ := exists_binary_refinement hK
    have hjopt := optimal_refinement w hkopt hJ.1 hKJ hw
    have hh := hbopt.2 J hJ
    have hjval := (optimal_iff_value w hn hJ.1).mp hjopt
    apply (optimal_iff_value w hn hbin.1).mpr
    have hlo := mrp_lower_bound w hbin.1
    rw [hjval] at hh
    exact le_antisymm hh hlo
  · intro ho; exact binary_optimal_of_optimal ho hbin

private def AtomOf (M : Family α) (x : α) (A : Finset α) : Prop :=
  (A ∈ M ∧ x ∈ A) ∨ (A = {x} ∧ ∀ e ∈ M, x ∉ e)

private theorem atom_exists (M : Family α) (x : α) : ∃ A, AtomOf M x A := by
  classical
  by_cases h : ∃ A ∈ M, x ∈ A
  · rcases h with ⟨A, hA, hx⟩
    exact ⟨A, Or.inl ⟨hA, hx⟩⟩
  · refine ⟨{x}, Or.inr ⟨rfl, ?_⟩⟩
    intro e he hx
    exact h ⟨e, he, hx⟩

private theorem atom_mem_star {X A : Finset α} {M : Family α} {x : α}
    (hx : x ∈ X) (hA : AtomOf M x A) : A ∈ starMatching X M := by
  rcases hA with ⟨hAM, _⟩ | ⟨rfl, _⟩
  · exact mem_starMatching.mpr (Or.inr (Or.inr hAM))
  · exact mem_starMatching.mpr (Or.inr (Or.inl ⟨x, hx, rfl⟩))

private theorem atom_contains {A : Finset α} {M : Family α} {x : α}
    (hA : AtomOf M x A) : x ∈ A := by
  rcases hA with ⟨_, hx⟩ | ⟨rfl, _⟩
  · exact hx
  · simp

private theorem edge_atom {A e : Finset α} {M : Family α} {x : α}
    (hM : Matching M) (hA : AtomOf M x A) (he : e ∈ M) :
    e = A ∨ Disjoint e A := by
  rcases hA with ⟨hAM, _⟩ | ⟨rfl, hu⟩
  · by_cases h : e = A
    · exact Or.inl h
    · exact Or.inr (hM.2 e he A hAM h)
  · exact Or.inr (by simpa using hu e he)

private theorem atom_side {X C A : Finset α} {M : Family α} {x : α}
    (hMS : M ⊆ splitPairs X C) (hxC : x ∈ C) (hA : AtomOf M x A) : A ⊆ C := by
  rcases hA with ⟨hAM, hxA⟩ | ⟨rfl, hu⟩
  · rcases Finset.mem_union.mp (hMS hAM) with hleft | hright
    · exact (mem_pairs.mp hleft).1
    · exact False.elim ((Finset.mem_sdiff.mp ((mem_pairs.mp hright).1 hxA)).2 hxC)
  · simpa using hxC

private theorem atom_outside {X C A : Finset α} {M : Family α} {x : α}
    (hMS : M ⊆ splitPairs X C) (hxX : x ∈ X) (hxC : x ∉ C)
    (hA : AtomOf M x A) : A ⊆ X \ C := by
  rcases hA with ⟨hAM, hxA⟩ | ⟨rfl, hu⟩
  · rcases Finset.mem_union.mp (hMS hAM) with hleft | hright
    · exact False.elim (hxC ((mem_pairs.mp hleft).1 hxA))
    · exact (mem_pairs.mp hright).1
  · simpa using Finset.mem_sdiff.mpr ⟨hxX, hxC⟩

/-- Every clade absent from a coarsest matching tree has a binary avoiding refinement. -/
theorem matching_binary_avoiding {X C : Finset α} {M : Family α}
    (hn : 3 ≤ X.card) (hMX : M ⊆ pairs X) (hM : Matching M)
    (hCX : C ⊆ X) (hc : 2 ≤ C.card) (hproper : C ≠ X)
    (habs : C ∉ starMatching X M) :
    ∃ K, BinaryHierarchy X K ∧ starMatching X M ⊆ K ∧ C ∉ K := by
  classical
  have hX : X.Nonempty := Finset.card_pos.mp (by omega)
  have hH := star_matching_hierarchy hX hMX hM
  by_cases hMS : M ⊆ splitPairs X C
  · have hC : C.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, haC⟩ := hC
    have hout : (X \ C).Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro hempty
      have hXC : X ⊆ C := Finset.sdiff_eq_empty_iff_subset.mp hempty
      exact hproper (Finset.Subset.antisymm hCX hXC)
    obtain ⟨b, hbout⟩ := hout
    rcases Finset.mem_sdiff.mp hbout with ⟨hbX, hbC⟩
    obtain ⟨A, hA⟩ := atom_exists M a
    obtain ⟨B, hB⟩ := atom_exists M b
    have haA := atom_contains hA
    have hbB := atom_contains hB
    have hAC : A ⊆ C := atom_side hMS haC hA
    have hBout : B ⊆ X \ C := atom_outside hMS hbX hbC hB
    have hAX : A ⊆ X := hAC.trans hCX
    have hBX : B ⊆ X := hBout.trans Finset.sdiff_subset
    have hCA : ¬ C ⊆ A := by
      intro h
      have hEq : C = A := Finset.Subset.antisymm h hAC
      apply habs
      simpa [hEq] using atom_mem_star (hCX haC) hA
    let D := A ∪ B
    have hDX : D ⊆ X := Finset.union_subset hAX hBX
    have hD : D.Nonempty := ⟨a, Finset.mem_union_left _ haA⟩
    have hMD : M ⊆ splitPairs X D := by
      intro e he
      have hec := hM.1 e he
      rcases edge_atom hM hA he with hEqA | hdA
      · apply Finset.mem_union_left
        exact mem_pairs.mpr ⟨by simpa [D, hEqA] using (Finset.subset_union_left : A ⊆ A ∪ B), hec⟩
      · rcases edge_atom hM hB he with hEqB | hdB
        · apply Finset.mem_union_left
          exact mem_pairs.mpr ⟨by simpa [D, hEqB] using (Finset.subset_union_right : B ⊆ A ∪ B), hec⟩
        · apply Finset.mem_union_right
          apply mem_pairs.mpr
          refine ⟨?_, hec⟩
          intro x hx
          apply Finset.mem_sdiff.mpr
          refine ⟨(mem_pairs.mp (hMX he)).1 hx, ?_⟩
          intro hxD
          rcases Finset.mem_union.mp hxD with hxA | hxB
          · exact Finset.disjoint_left.mp hdA hx hxA
          · exact Finset.disjoint_left.mp hdB hx hxB
    have hDtree := with_clade_hierarchy hX hD hDX hMD hM
    obtain ⟨K, hK, hsup⟩ := exists_binary_refinement hDtree
    have hHK : starMatching X M ⊆ K := (Finset.subset_insert _ _).trans hsup
    refine ⟨K, hK, hHK, ?_⟩
    intro hCK
    have hDK : D ∈ K := hsup (by simp [withClade])
    rcases hK.1.2.2.2 C hCK D hDK with hCD | hDC | hdis
    · apply hCA
      intro x hxC
      rcases Finset.mem_union.mp (hCD hxC) with hxA | hxB
      · exact hxA
      · exact False.elim ((Finset.mem_sdiff.mp (hBout hxB)).2 hxC)
    · exact hbC (hDC (Finset.mem_union_right _ hbB))
    · exact Finset.disjoint_left.mp hdis haC (Finset.mem_union_left _ haA)
  · obtain ⟨K, hK, hHK⟩ := exists_binary_refinement hH
    refine ⟨K, hK, hHK, ?_⟩
    intro hCK
    apply hMS
    intro e he
    have heK : e ∈ K := hHK (mem_starMatching.mpr (Or.inr (Or.inr he)))
    have heCh : e ∈ cherries X K := (cherries_mem (hMX he)).mpr heK
    exact clade_cherries_split hK.1 hCK hc heCh

/-- Restricting to fully resolved outputs leaves the exact optimum unchanged. -/
theorem binary_minimum_mrp_score (X : Finset α) (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (hw : Nonnegative X w) :
    (∃ H, BinaryHierarchy X H ∧
      mrpScore X w H = 2 * totalWeight X w - matchingNumber (pairs X) w) ∧
    (∀ H, BinaryHierarchy X H →
      2 * totalWeight X w - matchingNumber (pairs X) w ≤ mrpScore X w H) := by
  obtain ⟨H, hH, hv⟩ := (minimum_mrp_score X w hn).1
  obtain ⟨K, hK, hHK⟩ := exists_binary_refinement hH
  have hopt := optimal_refinement w ((optimal_iff_value w hn hH).mpr hv) hK.1 hHK hw
  exact ⟨⟨K, hK, (optimal_iff_value w hn hK.1).mp hopt⟩,
    fun J hJ => mrp_lower_bound w hJ.1⟩

theorem binary_forced_clade_minimum {X C : Finset α} (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (hCX : C ⊆ X) (hc : 2 ≤ C.card)
    (hw : Nonnegative X w) :
    (∃ H, BinaryHierarchy X H ∧ C ∈ H ∧
      mrpScore X w H = 2 * totalWeight X w - matchingNumber (splitPairs X C) w) ∧
    (∀ H, BinaryHierarchy X H → C ∈ H →
      2 * totalWeight X w - matchingNumber (splitPairs X C) w ≤ mrpScore X w H) := by
  have hmin := forced_clade_minimum w hn hCX hc hw
  obtain ⟨H, hH, hCH, hv⟩ := hmin.1
  obtain ⟨K, hK, hHK⟩ := exists_binary_refinement hH
  have hCK : C ∈ K := hHK hCH
  have hlo := hmin.2 K hK.1 hCK
  have hup := refinement_score_le w hH hK.1 hHK hw
  refine ⟨⟨K, hK, hCK, ?_⟩, fun J hJ hCJ => hmin.2 J hJ.1 hCJ⟩
  rw [hv] at hup
  exact le_antisymm hup hlo

theorem binary_forbidden_pair_minimum {X e : Finset α} (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (he : e ∈ pairs X) (hw : Nonnegative X w) :
    (∃ H, BinaryHierarchy X H ∧ e ∉ H ∧
      mrpScore X w H = 2 * totalWeight X w - matchingNumber ((pairs X).erase e) w) ∧
    (∀ H, BinaryHierarchy X H → e ∉ H →
      2 * totalWeight X w - matchingNumber ((pairs X).erase e) w ≤ mrpScore X w H) := by
  have hmin := forbidden_pair_minimum w hn he
  obtain ⟨M, hME, hM, hvM⟩ := exists_max_matching ((pairs X).erase e) w
  have hMX : M ⊆ pairs X := hME.trans (Finset.erase_subset _ _)
  have hX : X.Nonempty := Finset.card_pos.mp (by omega)
  have hH := star_matching_hierarchy hX hMX hM
  have habs : e ∉ starMatching X M := by
    intro heH
    have hm : e ∈ cherries X (starMatching X M) := (cherries_mem he).mpr heH
    rw [star_matching_cherries hn hMX] at hm
    have : e ∈ (pairs X).erase e := hME hm
    simpa using this
  have hecard := (mem_pairs.mp he).2
  have hproper : e ≠ X := by intro heq; subst e; omega
  obtain ⟨K, hK, hHK, hmiss⟩ := matching_binary_avoiding hn hMX hM
    (mem_pairs.mp he).1 (by omega) hproper habs
  have hup := refinement_score_le w hH hK.1 hHK hw
  have hlo := hmin.2 K hK.1 hmiss
  have hv : mrpScore X w (starMatching X M) =
      2 * totalWeight X w - matchingNumber ((pairs X).erase e) w := by
    rw [mrp_score_identity w hH, star_matching_cherries hn hMX, hvM]
  refine ⟨⟨K, hK, hmiss, ?_⟩, fun J hJ hnot => hmin.2 J hJ.1 hnot⟩
  rw [hv] at hup
  exact le_antisymm hup hlo

theorem binary_clade_possible_iff {X C : Finset α} (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (hCX : C ⊆ X) (hc : 2 ≤ C.card)
    (hw : Nonnegative X w) :
    (∃ H, BinaryOptimal X w H ∧ C ∈ H) ↔
      matchingNumber (pairs C) w + matchingNumber (pairs (X \ C)) w =
        matchingNumber (pairs X) w := by
  constructor
  · rintro ⟨H, hb, hCH⟩
    have ho := (binary_optimal_iff w hn hw hb.1).mp hb
    exact (clade_possible_iff w hn hCX hc hw).mp ⟨H, ho, hCH⟩
  · intro hval
    obtain ⟨H, ho, hCH⟩ := (clade_possible_iff w hn hCX hc hw).mpr hval
    obtain ⟨K, hK, hHK⟩ := exists_binary_refinement ho.1
    have hkopt := optimal_refinement w ho hK.1 hHK hw
    exact ⟨K, binary_optimal_of_optimal hkopt hK, hHK hCH⟩

/-- Binary-only strict consensus agrees with the all-tree strict consensus. -/
theorem binary_strict_consensus_characterization {X C : Finset α} (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (hCX : C ⊆ X) (hc : 2 ≤ C.card) (hproper : C ≠ X)
    (hw : Nonnegative X w) :
    (∀ H, BinaryOptimal X w H → C ∈ H) ↔
      C.card = 2 ∧
        matchingNumber ((pairs X).erase C) w < matchingNumber (pairs X) w := by
  rw [← strict_consensus_characterization w hn hCX hc hproper]
  constructor
  · intro hbinary H hopt
    by_contra hCH
    let M := cherries X H
    have hmax : MaxMatching (pairs X) w M := (optimizer_characterization w hn hopt.1).mp hopt
    have hstar := maximum_matching_tree w hn hmax
    have habs : C ∉ starMatching X M := by
      intro hC
      rcases mem_starMatching.mp hC with hroot | hs | hm
      · exact hproper hroot
      · rcases hs with ⟨x, hx, hxe⟩
        exact hCH (hxe ▸ hopt.1.2.1 x hx)
      · exact hCH (Finset.mem_filter.mp hm).2
    obtain ⟨K, hK, hsup, hmiss⟩ := matching_binary_avoiding hn hmax.1 hmax.2.1 hCX hc hproper habs
    have hsopt := (optimal_iff_value w hn hstar.1).mpr hstar.2
    have hkopt := optimal_refinement w hsopt hK.1 hsup hw
    exact hmiss (hbinary K (binary_optimal_of_optimal hkopt hK))
  · intro hall H hb
    exact hall H ((binary_optimal_iff w hn hw hb.1).mp hb)

end
end CherryMRP
