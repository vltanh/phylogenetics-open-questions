module

public import SharedClusters.Trees

@[expose] public section
namespace SharedClusters

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
theorem compatible_symm {A B : Finset X} (h : Compatible A B) : Compatible B A := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h.symm)

theorem child_above (T : PhyloTree X) {u C : Finset X}
    (hC : C ∈ T.clades) (hCu : C ⊂ u) :
    ∃ D, Child T u D ∧ C ⊆ D := by
  classical
  let F := T.clades.filter (fun D => C ⊆ D ∧ D ⊂ u)
  have hcF : C ∈ F := mem_filter.mpr ⟨hC, subset_rfl, hCu⟩
  obtain ⟨D, hD, hmax⟩ := F.exists_max_image Finset.card ⟨C, hcF⟩
  have hd := mem_filter.mp hD
  refine ⟨D, ⟨hd.1, hd.2.2, ?_⟩, hd.2.1⟩
  intro E hE hDE hEu
  have heF : E ∈ F := mem_filter.mpr ⟨hE, hd.2.1.trans hDE.1, hEu⟩
  have hc := Finset.card_lt_card hDE
  have hm := hmax E heF
  omega

theorem leaf_in_child (T : PhyloTree X) {u : Finset X} (_hu : u ∈ T.clades)
    (hc : 2 ≤ u.card) {x : X} (hx : x ∈ u) :
    ∃ C, Child T u C ∧ x ∈ C := by
  have hxu : ({x} : Finset X) ⊂ u := by
    refine ⟨singleton_subset_iff.mpr hx, ?_⟩
    intro hux
    have hh := card_le_card hux
    simp only [card_singleton] at hh
    omega
  obtain ⟨C, hC, hxC⟩ := child_above T (T.singleton_mem x) hxu
  exact ⟨C, hC, hxC (mem_singleton_self x)⟩

theorem siblingUnion_subset_parent (T : PhyloTree X) {u S : Finset X}
    (hS : SiblingUnion T u S) : S ⊆ u := by
  rcases hS with ⟨A, hA, rfl⟩
  intro x hx
  rcases mem_biUnion.mp hx with ⟨C, hC, hxC⟩
  exact ((mem_children T u C).mp (hA hC)).2.1.1 hxC

theorem siblingUnion_soft (T : PhyloTree X) {u S : Finset X}
    (hu : u ∈ T.clades) (hS : SiblingUnion T u S) : Soft T.clades S := by
  have hSu := siblingUnion_subset_parent T hS
  rcases hS with ⟨A, hA, rfl⟩
  intro D hD
  rcases T.laminar u hu D hD with hud | hdu | hud
  · exact Or.inl (hSu.trans hud)
  · by_cases heq : D = u
    · exact Or.inl (by simpa [heq] using hSu)
    · have hstrict : D ⊂ u := ⟨hdu, fun hud => heq (subset_antisymm hdu hud)⟩
      obtain ⟨C, hC, hDC⟩ := child_above T hD hstrict
      by_cases hcA : C ∈ A
      · exact Or.inr (Or.inl (fun x hx => mem_biUnion.mpr ⟨C, hcA, hDC hx⟩))
      · right; right
        rw [disjoint_left]
        intro x hx hxd
        rcases mem_biUnion.mp hx with ⟨E, hE, hxE⟩
        have he := (mem_children T u E).mp (hA hE)
        have heq := children_equal_of_meet T hC he (hDC hxd) hxE
        exact hcA (by simpa [heq] using hE)
  · right; right
    rw [disjoint_left] at hud ⊢
    intro x hx hxd
    exact hud (hSu hx) hxd

theorem soft_siblingUnion (T : PhyloTree X) {S : Finset X}
    (hcard : 2 ≤ S.card) (hS : Soft T.clades S) :
    ∃ u ∈ T.clades, SiblingUnion T u S := by
  classical
  let F := T.clades.filter (fun u => S ⊆ u)
  have hroot : univ ∈ F := mem_filter.mpr ⟨T.root_mem, subset_univ S⟩
  obtain ⟨u, hu, hmin⟩ := F.exists_min_image Finset.card ⟨univ, hroot⟩
  have hup := mem_filter.mp hu
  have huc : 2 ≤ u.card := hcard.trans (card_le_card hup.2)
  have hno : ∀ C, Child T u C → ¬ S ⊆ C := by
    intro C hC hSC
    have hcF : C ∈ F := mem_filter.mpr ⟨hC.1, hSC⟩
    have hm := hmin C hcF
    have hc := card_lt_card hC.2.1
    omega
  let A := (children T u).filter (fun C => C ⊆ S)
  refine ⟨u, hup.1, A, filter_subset _ _, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨C, hC, hxC⟩ := leaf_in_child T hup.1 huc (hup.2 hx)
    have hCS : C ⊆ S := by
      rcases hS C hC.1 with hSC | hCS | hdis
      · exact False.elim (hno C hC hSC)
      · exact hCS
      · exact False.elim ((disjoint_left.mp hdis) hx hxC)
    exact mem_biUnion.mpr ⟨C, mem_filter.mpr ⟨(mem_children T u C).mpr hC, hCS⟩, hxC⟩
  · intro hx
    rcases mem_biUnion.mp hx with ⟨C, hC, hxC⟩
    exact (mem_filter.mp hC).2 hxC

theorem shared_iff_soft (T U : PhyloTree X) {S : Finset X} (hcard : 2 ≤ S.card) :
    Shared T U S ↔ Soft (T.clades ∪ U.clades) S := by
  constructor
  · rintro ⟨u, hu, v, hv, hST, hSU⟩ C hC
    rcases mem_union.mp hC with hC | hC
    · exact siblingUnion_soft T hu hST C hC
    · exact siblingUnion_soft U hv hSU C hC
  · intro hS
    obtain ⟨u, hu, hST⟩ := soft_siblingUnion T hcard
      (fun C hC => hS C (mem_union.mpr (Or.inl hC)))
    obtain ⟨v, hv, hSU⟩ := soft_siblingUnion U hcard
      (fun C hC => hS C (mem_union.mpr (Or.inr hC)))
    exact ⟨u, hu, v, hv, hST, hSU⟩

omit [Fintype X] in
theorem compatible_inter {A B C : Finset X} (hA : Compatible A C)
    (hB : Compatible B C) : Compatible (A ∩ B) C := by
  rcases hA with hA | hA | hA
  · exact Or.inl ((inter_subset_left).trans hA)
  · rcases hB with hB | hB | hB
    · exact Or.inl ((inter_subset_right).trans hB)
    · exact Or.inr (Or.inl (subset_inter hA hB))
    · exact Or.inr (Or.inr (hB.mono_left inter_subset_right))
  · exact Or.inr (Or.inr (hA.mono_left inter_subset_left))

omit [Fintype X] in
theorem compatible_union_of_meet {A B C : Finset X}
    (hA : Compatible A C) (hB : Compatible B C) (hmeet : (A ∩ B).Nonempty) :
    Compatible (A ∪ B) C := by
  obtain ⟨x, hx⟩ := hmeet
  have hxA := (mem_inter.mp hx).1
  have hxB := (mem_inter.mp hx).2
  rcases hA with hA | hA | hA
  · rcases hB with hB | hB | hB
    · exact Or.inl (union_subset hA hB)
    · exact Or.inr (Or.inl (hB.trans subset_union_right))
    · exact False.elim ((disjoint_left.mp hB) hxB (hA hxA))
  · exact Or.inr (Or.inl (hA.trans subset_union_left))
  · rcases hB with hB | hB | hB
    · exact False.elim ((disjoint_left.mp hA) hxA (hB hxB))
    · exact Or.inr (Or.inl (hB.trans subset_union_right))
    · exact Or.inr (Or.inr (disjoint_union_left.mpr ⟨hA, hB⟩))

omit [Fintype X] in
theorem compatible_sdiff_of_outside {A B C : Finset X}
    (hA : Compatible A C) (hB : Compatible B C) (hout : (B \ A).Nonempty) :
    Compatible (A \ B) C := by
  rcases hA with hA | hA | hA
  · exact Or.inl (sdiff_subset.trans hA)
  · rcases hB with hB | hB | hB
    · obtain ⟨x, hx⟩ := hout
      exact False.elim ((mem_sdiff.mp hx).2 (hA (hB (mem_sdiff.mp hx).1)))
    · right; right
      rw [disjoint_left]
      intro x hx hxC
      exact (mem_sdiff.mp hx).2 (hB hxC)
    · right; left
      intro x hxC
      exact mem_sdiff.mpr ⟨hA hxC, fun hxB => (disjoint_left.mp hB) hxB hxC⟩
  · exact Or.inr (Or.inr (hA.mono_left sdiff_subset))

omit [Fintype X] in
theorem soft_inter {H : Finset (Finset X)} {A B : Finset X}
    (hA : Soft H A) (hB : Soft H B) : Soft H (A ∩ B) := by
  intro C hC
  exact compatible_inter (hA C hC) (hB C hC)

omit [Fintype X] in
theorem soft_union_of_meet {H : Finset (Finset X)} {A B : Finset X}
    (hA : Soft H A) (hB : Soft H B) (hmeet : (A ∩ B).Nonempty) : Soft H (A ∪ B) := by
  intro C hC
  exact compatible_union_of_meet (hA C hC) (hB C hC) hmeet

omit [Fintype X] in
theorem soft_sdiff_of_outside {H : Finset (Finset X)} {A B : Finset X}
    (hA : Soft H A) (hB : Soft H B) (hout : (B \ A).Nonempty) : Soft H (A \ B) := by
  intro C hC
  exact compatible_sdiff_of_outside (hA C hC) (hB C hC) hout

end SharedClusters
