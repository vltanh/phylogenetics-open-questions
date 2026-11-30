import SharedClusters.Sequences

namespace SharedClusters

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {H P : Finset (Finset X)}

theorem currentBlocks_subset (A : Finset (CurrentLeaf P)) : currentBlocks P A ⊆ P := by
  intro B hB
  rcases mem_image.mp hB with ⟨C, _, rfl⟩
  exact C.2

theorem mem_currentBlocks (A : Finset (CurrentLeaf P)) (B : CurrentLeaf P) :
    B.1 ∈ currentBlocks P A ↔ B ∈ A := by
  constructor
  · intro h
    rcases mem_image.mp h with ⟨C, hC, hEq⟩
    have heq : C = B := Subtype.ext hEq
    simpa [heq] using hC
  · intro h
    exact mem_image.mpr ⟨B, h, rfl⟩

theorem currentBlocks_subset_iff {A B : Finset (CurrentLeaf P)} :
    currentBlocks P A ⊆ currentBlocks P B ↔ A ⊆ B := by
  constructor
  · intro h C hC
    exact (mem_currentBlocks B C).mp (h ((mem_currentBlocks A C).mpr hC))
  · intro h C hC
    rcases mem_image.mp hC with ⟨D, hD, rfl⟩
    exact (mem_currentBlocks B D).mpr (h hD)

@[simp] theorem currentBlocks_card (A : Finset (CurrentLeaf P)) :
    (currentBlocks P A).card = A.card := by
  exact card_image_of_injective A Subtype.val_injective

@[simp] theorem currentBlocks_asCurrent {A : Finset (Finset X)} (hA : A ⊆ P) :
    currentBlocks P (asCurrent P A) = A := by
  classical
  ext B
  constructor
  · intro h
    rcases mem_image.mp h with ⟨C, hC, rfl⟩
    exact (mem_filter.mp hC).2
  · intro h
    exact mem_image.mpr ⟨⟨B, hA h⟩, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩

@[simp] theorem mem_projectClade (C : Finset X) (B : CurrentLeaf P) :
    B ∈ projectClade P C ↔ B.1 ⊆ C := by
  classical
  simp [projectClade]

@[simp] theorem mem_liftCurrent (A : Finset (CurrentLeaf P)) (x : X) :
    x ∈ liftCurrent P A ↔ ∃ B ∈ A, x ∈ B.1 := by
  classical
  simp only [liftCurrent, blockUnion, currentBlocks, mem_biUnion, mem_image]
  constructor
  · rintro ⟨C, ⟨B, hB, rfl⟩, hx⟩
    exact ⟨B, hB, hx⟩
  · rintro ⟨B, hB, hx⟩
    exact ⟨B.1, ⟨B, hB, rfl⟩, hx⟩

theorem liftCurrent_subset_iff (hP : BlockPartition H P) (A B : Finset (CurrentLeaf P)) :
    liftCurrent P A ⊆ liftCurrent P B ↔ A ⊆ B := by
  exact (blockUnion_subset_iff hP (currentBlocks_subset A) (currentBlocks_subset B)).trans
    currentBlocks_subset_iff

theorem liftCurrent_disjoint_iff (hP : BlockPartition H P) (A B : Finset (CurrentLeaf P)) :
    Disjoint (liftCurrent P A) (liftCurrent P B) ↔ Disjoint A B := by
  constructor
  · intro h
    rw [disjoint_left]
    intro C hCA hCB
    obtain ⟨x, hx⟩ := hP.1 C.1 C.2
    exact (disjoint_left.mp h) ((mem_liftCurrent A x).mpr ⟨C, hCA, hx⟩)
      ((mem_liftCurrent B x).mpr ⟨C, hCB, hx⟩)
  · intro h
    rw [disjoint_left]
    intro x hxA hxB
    rcases (mem_liftCurrent A x).mp hxA with ⟨C, hC, hxC⟩
    rcases (mem_liftCurrent B x).mp hxB with ⟨D, hD, hxD⟩
    have heq : C = D := Subtype.ext (blocks_equal_of_meet hP C.2 D.2 hxC hxD)
    exact (disjoint_left.mp h) hC (by simpa [heq] using hD)

theorem compatible_lifts_iff (hP : BlockPartition H P) (A B : Finset (CurrentLeaf P)) :
    Compatible (liftCurrent P A) (liftCurrent P B) ↔ Compatible A B := by
  unfold Compatible
  rw [liftCurrent_subset_iff hP, liftCurrent_subset_iff hP, liftCurrent_disjoint_iff hP]

theorem project_mono {C D : Finset X} (hCD : C ⊆ D) :
    projectClade P C ⊆ projectClade P D := by
  intro B hB
  exact (mem_projectClade D B).mpr (((mem_projectClade C B).mp hB).trans hCD)

theorem compatible_projected (hP : BlockPartition H P) {C D : Finset X}
    (hCD : Compatible C D) : Compatible (projectClade P C) (projectClade P D) := by
  rcases hCD with hCD | hDC | hd
  · exact Or.inl (project_mono hCD)
  · exact Or.inr (Or.inl (project_mono hDC))
  · right; right
    rw [disjoint_left]
    intro B hBC hBD
    obtain ⟨x, hx⟩ := hP.1 B.1 B.2
    exact (disjoint_left.mp hd) (((mem_projectClade C B).mp hBC) hx)
      (((mem_projectClade D B).mp hBD) hx)

theorem compatible_singleton {α : Type*} [DecidableEq α] (A : Finset α) (x : α) :
    Compatible A {x} := by
  by_cases hx : x ∈ A
  · exact Or.inr (Or.inl (singleton_subset_iff.mpr hx))
  · right; right
    rw [disjoint_left]
    intro y hyA hy
    have heq := mem_singleton.mp hy
    exact hx (heq ▸ hyA)

/-- A literal quotient hierarchy: project every original hard clade, delete
empty projections, and retain the singleton current leaves. -/
noncomputable def quotientTree (T : PhyloTree X) (hP : BlockPartition H P) :
    PhyloTree (CurrentLeaf P) := by
  classical
  have hPne : P.Nonempty := by
    obtain ⟨x, hx⟩ := T.nonempty univ T.root_mem
    have hxP : x ∈ P.biUnion id := by rw [hP.2.2.1]; exact mem_univ x
    rcases mem_biUnion.mp hxP with ⟨B, hB, _⟩
    exact ⟨B, hB⟩
  have huniv : (univ : Finset (CurrentLeaf P)).Nonempty := by
    obtain ⟨B, hB⟩ := hPne
    exact ⟨⟨B, hB⟩, mem_univ _⟩
  have hproj : projectClade P (univ : Finset X) = univ := by
    ext B
    simp [projectClade]
  refine ⟨quotientClades T P, ?_, ?_, ?_, ?_⟩
  · apply mem_union.mpr
    left
    exact mem_filter.mpr ⟨mem_image.mpr ⟨univ, T.root_mem, hproj⟩, huniv⟩
  · intro B
    exact mem_union.mpr (Or.inr (mem_image.mpr ⟨B, mem_univ B, rfl⟩))
  · intro C hC
    rcases mem_union.mp hC with hC | hC
    · exact (mem_filter.mp hC).2
    · rcases mem_image.mp hC with ⟨B, _, rfl⟩
      exact singleton_nonempty B
  · intro C hC D hD
    rcases mem_union.mp hC with hC | hC
    · rcases mem_image.mp (mem_filter.mp hC).1 with ⟨C', hC', rfl⟩
      rcases mem_union.mp hD with hD | hD
      · rcases mem_image.mp (mem_filter.mp hD).1 with ⟨D', hD', rfl⟩
        exact compatible_projected hP (T.laminar C' hC' D' hD')
      · rcases mem_image.mp hD with ⟨B, _, rfl⟩
        exact compatible_singleton _ B
    · rcases mem_image.mp hC with ⟨B, _, rfl⟩
      exact compatible_symm (compatible_singleton D B)

theorem clade_inside_or_projection (hP : BlockPartition H P) {C : Finset X}
    (hC : C ∈ H) :
    (∃ B ∈ P, C ⊆ B) ∨ C = liftCurrent P (projectClade P C) := by
  classical
  by_cases hin : ∃ B ∈ P, C ⊆ B
  · exact Or.inl hin
  · right
    ext x
    constructor
    · intro hx
      have hxP : x ∈ P.biUnion id := by rw [hP.2.2.1]; exact mem_univ x
      rcases mem_biUnion.mp hxP with ⟨B, hB, hxB⟩
      have hBC : B ⊆ C := by
        rcases hP.2.2.2 B hB C hC with hBC | hCB | hd
        · exact hBC
        · exact False.elim (hin ⟨B, hB, hCB⟩)
        · exact False.elim ((disjoint_left.mp hd) hxB hx)
      exact (mem_liftCurrent _ x).mpr ⟨⟨B, hB⟩, (mem_projectClade C _).mpr hBC, hxB⟩
    · intro hx
      rcases (mem_liftCurrent _ x).mp hx with ⟨B, hB, hxB⟩
      exact ((mem_projectClade C B).mp hB) hxB

theorem compatible_inside_block (hP : BlockPartition H P) (A : Finset (CurrentLeaf P))
    {C B : Finset X} (hB : B ∈ P) (hCB : C ⊆ B) : Compatible (liftCurrent P A) C := by
  classical
  let b : CurrentLeaf P := ⟨B, hB⟩
  by_cases hbA : b ∈ A
  · right; left
    intro x hx
    exact (mem_liftCurrent A x).mpr ⟨b, hbA, hCB hx⟩
  · right; right
    rw [disjoint_left]
    intro x hxA hxC
    rcases (mem_liftCurrent A x).mp hxA with ⟨D, hD, hxD⟩
    have heq : D = b := Subtype.ext (blocks_equal_of_meet hP D.2 hB hxD (hCB hxC))
    exact hbA (by simpa [heq] using hD)

theorem compatible_to_projection (hP : BlockPartition H P) (A : Finset (CurrentLeaf P))
    {C : Finset X} (hC : Compatible (liftCurrent P A) C) : Compatible A (projectClade P C) := by
  rcases hC with hAC | hCA | hd
  · left
    intro B hB
    apply (mem_projectClade C B).mpr
    intro x hx
    exact hAC ((mem_liftCurrent A x).mpr ⟨B, hB, hx⟩)
  · right; left
    intro B hB
    obtain ⟨x, hx⟩ := hP.1 B.1 B.2
    have hxA := hCA (((mem_projectClade C B).mp hB) hx)
    have hbA := block_of_union hP (currentBlocks_subset A) B.2 hx hxA
    exact (mem_currentBlocks A B).mp hbA
  · right; right
    rw [disjoint_left]
    intro B hBA hBC
    obtain ⟨x, hx⟩ := hP.1 B.1 B.2
    exact (disjoint_left.mp hd) ((mem_liftCurrent A x).mpr ⟨B, hBA, hx⟩)
      (((mem_projectClade C B).mp hBC) hx)

theorem quotient_soft_iff (T : PhyloTree X) (hP : BlockPartition H P)
    (hT : T.clades ⊆ H) (A : Finset (CurrentLeaf P)) :
    Soft (quotientTree T hP).clades A ↔ Soft T.clades (liftCurrent P A) := by
  classical
  constructor
  · intro hA C hC
    rcases clade_inside_or_projection hP (hT hC) with ⟨B, hB, hCB⟩ | hproj
    · exact compatible_inside_block hP A hB hCB
    · have hne : (projectClade P C).Nonempty := by
        obtain ⟨x, hx⟩ := T.nonempty C hC
        rw [hproj] at hx
        rcases (mem_liftCurrent _ x).mp hx with ⟨B, hB, _⟩
        exact ⟨B, hB⟩
      have hpMem : projectClade P C ∈ (quotientTree T hP).clades := by
        change projectClade P C ∈ quotientClades T P
        exact mem_union.mpr (Or.inl (mem_filter.mpr
          ⟨mem_image.mpr ⟨C, hC, rfl⟩, hne⟩))
      have hComp := (compatible_lifts_iff hP A (projectClade P C)).mpr (hA _ hpMem)
      simpa [← hproj] using hComp
  · intro hA C hC
    change C ∈ quotientClades T P at hC
    rcases mem_union.mp hC with hC | hC
    · rcases mem_image.mp (mem_filter.mp hC).1 with ⟨D, hD, rfl⟩
      exact compatible_to_projection hP A (hA D hD)
    · rcases mem_image.mp hC with ⟨B, _, rfl⟩
      exact compatible_singleton A B

/-- Literal common sibling unions in both collapsed trees are exactly the
legal current-block choices used by the global sequence theorem. -/
theorem quotient_shared_iff_legal (T U : PhyloTree X)
    (hP : BlockPartition (T.clades ∪ U.clades) P) (A : Finset (CurrentLeaf P))
    (hc : 2 ≤ A.card) :
    Shared (quotientTree T hP) (quotientTree U hP) A ↔
      Legal (T.clades ∪ U.clades) P (currentBlocks P A) := by
  rw [shared_iff_soft _ _ hc]
  constructor
  · intro hA
    refine ⟨currentBlocks_subset A, by simpa using hc, ?_⟩
    intro C hC
    rcases mem_union.mp hC with hC | hC
    · have hsoft : Soft (quotientTree T hP).clades A :=
        fun D hD => hA D (mem_union.mpr (Or.inl hD))
      exact ((quotient_soft_iff T hP subset_union_left A).mp hsoft) C hC
    · have hsoft : Soft (quotientTree U hP).clades A :=
        fun D hD => hA D (mem_union.mpr (Or.inr hD))
      exact ((quotient_soft_iff U hP subset_union_right A).mp hsoft) C hC
  · intro hA C hC
    rcases mem_union.mp hC with hC | hC
    · apply ((quotient_soft_iff T hP subset_union_left A).mpr ?_) C hC
      intro D hD
      exact hA.2.2 D (mem_union.mpr (Or.inl hD))
    · apply ((quotient_soft_iff U hP subset_union_right A).mpr ?_) C hC
      intro D hD
      exact hA.2.2 D (mem_union.mpr (Or.inr hD))

end SharedClusters
