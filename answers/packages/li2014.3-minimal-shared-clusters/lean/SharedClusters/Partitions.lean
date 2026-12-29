module

public import SharedClusters.Soft
public import Mathlib.Data.Finset.Powerset

@[expose] public section
namespace SharedClusters

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {H P A B : Finset (Finset X)}

theorem blocks_equal_of_meet (hP : BlockPartition H P) {B C : Finset X}
    (hB : B ∈ P) (hC : C ∈ P) {x : X} (hxB : x ∈ B) (hxC : x ∈ C) : B = C := by
  by_contra hne
  exact (disjoint_left.mp (hP.2.1 B hB C hC hne)) hxB hxC

omit [Fintype X] in
theorem blockUnion_mono {A B : Finset (Finset X)} (hAB : A ⊆ B) :
    blockUnion A ⊆ blockUnion B := by
  intro x hx
  rcases mem_biUnion.mp hx with ⟨C, hC, hxC⟩
  exact mem_biUnion.mpr ⟨C, hAB hC, hxC⟩

omit [Fintype X] in
theorem subset_blockUnion {A : Finset (Finset X)} {C : Finset X} (hC : C ∈ A) :
    C ⊆ blockUnion A := by
  intro x hx
  exact mem_biUnion.mpr ⟨C, hC, hx⟩

theorem block_of_union (hP : BlockPartition H P) (hA : A ⊆ P)
    {C : Finset X} (hC : C ∈ P) {x : X} (hxC : x ∈ C)
    (hxA : x ∈ blockUnion A) : C ∈ A := by
  rcases mem_biUnion.mp hxA with ⟨D, hD, hxD⟩
  have heq := blocks_equal_of_meet hP hC (hA hD) hxC hxD
  simpa [heq] using hD

theorem blockUnion_subset_iff (hP : BlockPartition H P) (hA : A ⊆ P) (hB : B ⊆ P) :
    blockUnion A ⊆ blockUnion B ↔ A ⊆ B := by
  constructor
  · intro h C hC
    obtain ⟨x, hx⟩ := hP.1 C (hA hC)
    exact block_of_union hP hB (hA hC) hx (h (subset_blockUnion hC hx))
  · exact blockUnion_mono

theorem blockUnion_injective (hP : BlockPartition H P) (hA : A ⊆ P) (hB : B ⊆ P)
    (heq : blockUnion A = blockUnion B) : A = B := by
  apply subset_antisymm
  · exact (blockUnion_subset_iff hP hA hB).mp (by rw [heq])
  · exact (blockUnion_subset_iff hP hB hA).mp (by rw [heq])

omit [Fintype X] in
@[simp] theorem blockUnion_union (A B : Finset (Finset X)) :
    blockUnion (A ∪ B) = blockUnion A ∪ blockUnion B := by
  ext x
  simp [blockUnion, mem_biUnion]
  aesop

omit [Fintype X] in
@[simp] theorem blockUnion_insert (C : Finset X) (A : Finset (Finset X)) :
    blockUnion (insert C A) = C ∪ blockUnion A := by
  simp [blockUnion, biUnion_insert]

theorem blockUnion_inter (hP : BlockPartition H P) (hA : A ⊆ P) (hB : B ⊆ P) :
    blockUnion (A ∩ B) = blockUnion A ∩ blockUnion B := by
  ext x
  constructor
  · intro hx
    rcases mem_biUnion.mp hx with ⟨C, hC, hxC⟩
    have hc := mem_inter.mp hC
    exact mem_inter.mpr ⟨subset_blockUnion hc.1 hxC, subset_blockUnion hc.2 hxC⟩
  · intro hx
    have hp := mem_inter.mp hx
    rcases mem_biUnion.mp hp.1 with ⟨C, hC, hxC⟩
    have hcB := block_of_union hP hB (hA hC) hxC hp.2
    exact mem_biUnion.mpr ⟨C, mem_inter.mpr ⟨hC, hcB⟩, hxC⟩

theorem blockUnion_sdiff (hP : BlockPartition H P) (hA : A ⊆ P) (hB : B ⊆ P) :
    blockUnion (A \ B) = blockUnion A \ blockUnion B := by
  ext x
  constructor
  · intro hx
    rcases mem_biUnion.mp hx with ⟨C, hC, hxC⟩
    have hc := mem_sdiff.mp hC
    refine mem_sdiff.mpr ⟨subset_blockUnion hc.1 hxC, ?_⟩
    intro hxB
    exact hc.2 (block_of_union hP hB (hA hc.1) hxC hxB)
  · intro hx
    have hp := mem_sdiff.mp hx
    rcases mem_biUnion.mp hp.1 with ⟨C, hC, hxC⟩
    have hcB : C ∉ B := fun hc => hp.2 (subset_blockUnion hc hxC)
    exact mem_biUnion.mpr ⟨C, mem_sdiff.mpr ⟨hC, hcB⟩, hxC⟩

theorem blockUnion_nonempty (hP : BlockPartition H P) (hA : A ⊆ P) (hne : A.Nonempty) :
    (blockUnion A).Nonempty := by
  obtain ⟨C, hC⟩ := hne
  obtain ⟨x, hx⟩ := hP.1 C (hA hC)
  exact ⟨x, subset_blockUnion hC hx⟩

theorem blockUnion_disjoint (hP : BlockPartition H P) (hA : A ⊆ P) (hB : B ⊆ P)
    (hAB : Disjoint A B) : Disjoint (blockUnion A) (blockUnion B) := by
  rw [disjoint_left]
  intro x hxA hxB
  rcases mem_biUnion.mp hxA with ⟨C, hC, hxC⟩
  exact (disjoint_left.mp hAB) hC (block_of_union hP hB (hA hC) hxC hxB)

theorem blockUnion_not_mem (hP : BlockPartition H P) (hA : A ⊆ P) (hc : 2 ≤ A.card) :
    blockUnion A ∉ P := by
  intro hjoin
  have hsub : A ⊆ {blockUnion A} := by
    intro C hC
    obtain ⟨x, hx⟩ := hP.1 C (hA hC)
    have heq := blocks_equal_of_meet hP (hA hC) hjoin hx (subset_blockUnion hC hx)
    exact mem_singleton.mpr heq
  have hn := card_le_card hsub
  simp only [card_singleton] at hn
  omega

theorem merge_card (hP : BlockPartition H P) (hA : A ⊆ P) (hc : 2 ≤ A.card) :
    (mergeBlocks P A).card + A.card = P.card + 1 := by
  have hn : blockUnion A ∉ P \ A := fun h => blockUnion_not_mem hP hA hc (mem_sdiff.mp h).1
  have hh := card_sdiff_add_card_eq_card hA
  unfold mergeBlocks
  rw [card_insert_of_notMem hn]
  omega

theorem merge_decreases (hP : BlockPartition H P) (hA : Legal H P A) :
    (mergeBlocks P A).card < P.card := by
  have hcard := hA.2.1
  have hh := merge_card hP hA.1 hcard
  omega

theorem merge_partition (hP : BlockPartition H P) (hA : Legal H P A) :
    BlockPartition H (mergeBlocks P A) := by
  classical
  have hnot := blockUnion_not_mem hP hA.1 hA.2.1
  have hcard := hA.2.1
  have hne : A.Nonempty := card_pos.mp (by omega)
  have hnew := blockUnion_nonempty hP hA.1 hne
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C hC
    rcases mem_insert.mp hC with rfl | hC
    · exact hnew
    · exact hP.1 C (mem_sdiff.mp hC).1
  · intro C hC D hD hCD
    rcases mem_insert.mp hC with rfl | hC <;> rcases mem_insert.mp hD with rfl | hD
    · exact False.elim (hCD rfl)
    · rw [disjoint_left]
      intro x hxA hxD
      exact (mem_sdiff.mp hD).2 (block_of_union hP hA.1 (mem_sdiff.mp hD).1 hxD hxA)
    · rw [disjoint_left]
      intro x hxC hxA
      exact (mem_sdiff.mp hC).2 (block_of_union hP hA.1 (mem_sdiff.mp hC).1 hxC hxA)
    · exact hP.2.1 C (mem_sdiff.mp hC).1 D (mem_sdiff.mp hD).1 hCD
  · change blockUnion (insert (blockUnion A) (P \ A)) = univ
    rw [blockUnion_insert]
    have hh : blockUnion A ∪ blockUnion (P \ A) = blockUnion P := by
      rw [← blockUnion_union]
      congr 1
      ext C
      simp only [mem_union, mem_sdiff]
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact hA.1 h
        · exact h
      · intro h
        by_cases hcA : C ∈ A
        · exact Or.inl hcA
        · exact Or.inr ⟨h, hcA⟩
    exact hh.trans hP.2.2.1
  · intro C hC
    rcases mem_insert.mp hC with rfl | hC
    · exact hA.2.2
    · exact hP.2.2.2 C (mem_sdiff.mp hC).1

omit [Fintype X] in
theorem minimal_exists_inside (hA : Legal H P A) :
    ∃ B, Minimal H P B ∧ B ⊆ A := by
  classical
  let F := A.powerset.filter (Legal H P)
  have haF : A ∈ F := mem_filter.mpr ⟨mem_powerset.mpr subset_rfl, hA⟩
  obtain ⟨B, hB, hmin⟩ := F.exists_min_image Finset.card ⟨A, haF⟩
  have hb := mem_filter.mp hB
  have hbA := mem_powerset.mp hb.1
  refine ⟨B, ⟨hb.2, ?_⟩, hbA⟩
  intro C hC hCB
  have hcF : C ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (hCB.trans hbA), hC⟩
  exact eq_of_subset_of_card_le hCB (hmin C hcF)

omit [Fintype X] in
theorem pair_minimal (hA : Legal H P A) (hc : A.card = 2) : Minimal H P A := by
  refine ⟨hA, ?_⟩
  intro B hB hBA
  exact eq_of_subset_of_card_le hBA (hc.trans_le hB.2.1)

end SharedClusters
