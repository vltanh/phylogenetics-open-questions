import SharedClusters.Partitions

namespace SharedClusters

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {H P A B : Finset (Finset X)}

theorem nonempty_sdiff_of_not_subset {α : Type*} [DecidableEq α]
    {A B : Finset α} (h : ¬ A ⊆ B) : (A \ B).Nonempty := by
  classical
  by_contra hn
  apply h
  intro x hx
  by_contra hxB
  exact hn ⟨x, mem_sdiff.mpr ⟨hx, hxB⟩⟩

theorem card_split_inter {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A \ B).card + (A ∩ B).card = A.card := by
  have hh := card_sdiff_add_card_eq_card (show A ∩ B ⊆ A from inter_subset_left)
  have heq : A \ (A ∩ B) = A \ B := by
    ext x
    simp only [mem_sdiff, mem_inter]
    tauto
  simpa [heq] using hh

theorem minimal_not_subset (hA : Minimal H P A) (hB : Minimal H P B) (hne : A ≠ B) :
    ¬ A ⊆ B := by
  intro hAB
  exact hne (hB.2 A hA.1 hAB)

theorem minimal_inter_small (hP : BlockPartition H P)
    (hA : Minimal H P A) (hB : Minimal H P B) (hne : A ≠ B) :
    (A ∩ B).card ≤ 1 := by
  by_contra hc
  have hlegal : Legal H P (A ∩ B) := by
    refine ⟨inter_subset_left.trans hA.1.1, by omega, ?_⟩
    rw [blockUnion_inter hP hA.1.1 hB.1.1]
    exact soft_inter hA.1.2.2 hB.1.2.2
  have heq := hA.2 (A ∩ B) hlegal inter_subset_left
  exact minimal_not_subset hA hB hne (by simpa [heq] using (inter_subset_right : A ∩ B ⊆ B))

theorem minimal_difference_small (hP : BlockPartition H P)
    (hA : Minimal H P A) (hB : Minimal H P B) (hne : A ≠ B)
    (hmeet : (A ∩ B).Nonempty) : (A \ B).card ≤ 1 := by
  have hout : (B \ A).Nonempty :=
    nonempty_sdiff_of_not_subset (minimal_not_subset hB hA (Ne.symm hne))
  have hout' : (blockUnion B \ blockUnion A).Nonempty := by
    rw [← blockUnion_sdiff hP hB.1.1 hA.1.1]
    exact blockUnion_nonempty hP (sdiff_subset.trans hB.1.1) hout
  by_contra hc
  have hlegal : Legal H P (A \ B) := by
    refine ⟨sdiff_subset.trans hA.1.1, by omega, ?_⟩
    rw [blockUnion_sdiff hP hA.1.1 hB.1.1]
    exact soft_sdiff_of_outside hA.1.2.2 hB.1.2.2 hout'
  have heq := hA.2 (A \ B) hlegal sdiff_subset
  obtain ⟨C, hC⟩ := hmeet
  have hcA := (mem_inter.mp hC).1
  have hcB := (mem_inter.mp hC).2
  have hcDiff : C ∈ A \ B := by simpa [heq] using hcA
  exact (mem_sdiff.mp hcDiff).2 hcB

/-- Two distinct intersecting inclusion-minimal choices are both pairs.
This is derived from the hard-clade compatibility family, not assumed. -/
theorem minimal_overlap_pairs (hP : BlockPartition H P)
    (hA : Minimal H P A) (hB : Minimal H P B) (hne : A ≠ B)
    (hmeet : (A ∩ B).Nonempty) :
    A.card = 2 ∧ B.card = 2 ∧ (A \ B).card = 1 ∧ (B \ A).card = 1 := by
  have hi := minimal_inter_small hP hA hB hne
  have ha := minimal_difference_small hP hA hB hne hmeet
  have hmeet' : (B ∩ A).Nonempty := by simpa [inter_comm] using hmeet
  have hb := minimal_difference_small hP hB hA (Ne.symm hne) hmeet'
  have hsplitA := card_split_inter A B
  have hsplitB := card_split_inter B A
  have hinter : (B ∩ A).card = (A ∩ B).card := by rw [inter_comm]
  have hac := hA.1.2.1
  have hbc := hB.1.2.1
  omega

theorem residual_subset (hB : B ⊆ P) : residualChoice A B ⊆ mergeBlocks P A := by
  intro C hC
  rcases mem_insert.mp hC with rfl | hC
  · exact mem_insert_self _ _
  · have hc := mem_sdiff.mp hC
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨hB hc.1, hc.2⟩)

theorem residual_union (hP : BlockPartition H P) (hA : A ⊆ P) (hB : B ⊆ P) :
    blockUnion (residualChoice A B) = blockUnion (A ∪ B) := by
  unfold residualChoice
  rw [blockUnion_insert, blockUnion_sdiff hP hB hA, blockUnion_union]
  ext x
  simp only [mem_union, mem_sdiff]
  tauto

theorem residual_card (hP : BlockPartition H P) (hA : A ⊆ P)
    (hc : 2 ≤ A.card) (hB : B ⊆ P) :
    (residualChoice A B).card = (B \ A).card + 1 := by
  have hn : blockUnion A ∉ B \ A :=
    fun h => blockUnion_not_mem hP hA hc (hB (mem_sdiff.mp h).1)
  exact card_insert_of_notMem hn

/-- The two-stage contraction is literally the one-stage union contraction. -/
theorem merge_residual (hP : BlockPartition H P) (hA : A ⊆ P)
    (hc : 2 ≤ A.card) (hB : B ⊆ P) :
    mergeBlocks (mergeBlocks P A) (residualChoice A B) = mergeBlocks P (A ∪ B) := by
  have hn := blockUnion_not_mem hP hA hc
  have hu := residual_union hP hA hB
  unfold mergeBlocks
  rw [hu]
  ext C
  simp only [residualChoice, mem_insert, mem_sdiff, mem_union]
  by_cases heq : C = blockUnion A
  · subst C
    simp [hn]
  · simp only [heq, false_or]
    tauto

theorem disjoint_choice_after (hA : Legal H P A) (hB : Minimal H P B)
    (hAB : Disjoint A B) : Minimal H (mergeBlocks P A) B := by
  have hbP : B ⊆ mergeBlocks P A := by
    intro C hC
    exact mem_insert_of_mem (mem_sdiff.mpr
      ⟨hB.1.1 hC, fun hcA => (disjoint_left.mp hAB) hcA hC⟩)
  refine ⟨⟨hbP, hB.1.2⟩, ?_⟩
  intro C hC hCB
  exact hB.2 C ⟨hCB.trans hB.1.1, hC.2⟩ hCB

theorem merge_disjoint_commute (hP : BlockPartition H P)
    (hA : Legal H P A) (hB : Legal H P B) (hAB : Disjoint A B) :
    mergeBlocks (mergeBlocks P A) B = mergeBlocks (mergeBlocks P B) A := by
  have haP := blockUnion_not_mem hP hA.1 hA.2.1
  have hbP := blockUnion_not_mem hP hB.1 hB.2.1
  have haB : blockUnion A ∉ B := fun h => haP (hB.1 h)
  have hbA : blockUnion B ∉ A := fun h => hbP (hA.1 h)
  ext C
  simp only [mergeBlocks, mem_insert, mem_sdiff]
  by_cases hca : C = blockUnion A <;> by_cases hcb : C = blockUnion B
  · simp [hca, hcb, haB]
  · subst C
    simp [haP, haB]
  · subst C
    simp [hbP, hbA]
  · simp only [hca, hcb, false_or]
    tauto

theorem overlap_choice_after (hP : BlockPartition H P)
    (hA : Minimal H P A) (hB : Minimal H P B) (hne : A ≠ B)
    (hmeet : (A ∩ B).Nonempty) :
    Minimal H (mergeBlocks P A) (residualChoice A B) := by
  have hpairs := minimal_overlap_pairs hP hA hB hne hmeet
  have hc : (residualChoice A B).card = 2 := by
    rw [residual_card hP hA.1.1 hA.1.2.1 hB.1.1, hpairs.2.2.2]
  apply pair_minimal (H := H) (P := mergeBlocks P A) (A := residualChoice A B) ?_ hc
  refine ⟨residual_subset hB.1.1, by omega, ?_⟩
  rw [residual_union hP hA.1.1 hB.1.1, blockUnion_union]
  apply soft_union_of_meet hA.1.2.2 hB.1.2.2
  rw [← blockUnion_inter hP hA.1.1 hB.1.1]
  exact blockUnion_nonempty hP (inter_subset_left.trans hA.1.1) hmeet

/-- The strong diamond for literal current-block contractions. -/
theorem minimal_step_diamond (hP : BlockPartition H P) {Q R : Finset (Finset X)}
    (hQ : MinimalStep H P Q) (hR : MinimalStep H P R) :
    Q = R ∨ ∃ S, MinimalStep H Q S ∧ MinimalStep H R S := by
  classical
  rcases hQ with ⟨A, hA, rfl⟩
  rcases hR with ⟨B, hB, rfl⟩
  by_cases hab : A = B
  · exact Or.inl (by rw [hab])
  · right
    by_cases hd : Disjoint A B
    · refine ⟨mergeBlocks (mergeBlocks P A) B,
        ⟨B, disjoint_choice_after hA.1 hB hd, rfl⟩,
        ⟨A, disjoint_choice_after hB.1 hA hd.symm, ?_⟩⟩
      exact merge_disjoint_commute hP hA.1 hB.1 hd
    · have hmeet : (A ∩ B).Nonempty := by
        by_contra hn
        apply hd
        rw [disjoint_left]
        intro C hCA hCB
        exact hn ⟨C, mem_inter.mpr ⟨hCA, hCB⟩⟩
      have hmeet' : (B ∩ A).Nonempty := by simpa [inter_comm] using hmeet
      refine ⟨mergeBlocks P (A ∪ B),
        ⟨residualChoice A B, overlap_choice_after hP hA hB hab hmeet, ?_⟩,
        ⟨residualChoice B A, overlap_choice_after hP hB hA (Ne.symm hab) hmeet', ?_⟩⟩
      · exact (merge_residual hP hA.1.1 hA.1.2.1 hB.1.1).symm
      · simpa [union_comm] using (merge_residual hP hB.1.1 hB.1.2.1 hA.1.1).symm

end SharedClusters
