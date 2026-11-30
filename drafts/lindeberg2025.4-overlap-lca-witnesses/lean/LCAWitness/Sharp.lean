import LCAWitness.Posets

namespace LCAWitness
open Finset
variable {α : Type*} [DecidableEq α]

theorem sharp_cluster_subset {U C : Finset α} (hC : C ∈ sharpClusters U) : C ⊆ U := by
  rcases mem_insert.mp hC with rfl | hC
  · exact Subset.refl _
  rcases mem_union.mp hC with hC | hC
  · obtain ⟨x, _, rfl⟩ := mem_image.mp hC
    exact erase_subset _ _
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hC
    exact singleton_subset_iff.mpr hx

theorem sharp_cluster_nonempty {U C : Finset α} (hU : 3 ≤ U.card)
    (hC : C ∈ sharpClusters U) : C.Nonempty := by
  rcases mem_insert.mp hC with rfl | hC
  · exact card_pos.mp (by omega)
  rcases mem_union.mp hC with hC | hC
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hC
    apply card_pos.mp
    rw [card_erase_of_mem hx]
    omega
  · obtain ⟨x, _, rfl⟩ := mem_image.mp hC
    exact singleton_nonempty _

theorem coSingletons_card (U : Finset α) : (coSingletons U).card = U.card := by
  unfold coSingletons
  apply card_image_of_injOn
  intro a ha b hb heq
  by_contra hne
  have hamem : a ∈ U.erase b := mem_erase.mpr ⟨hne, ha⟩
  have hnot : a ∉ U.erase a := notMem_erase _ _
  apply hnot
  simpa only [heq] using hamem

theorem coSingletons_overlap {U : Finset α} (hU : 3 ≤ U.card) :
    PairwiseOverlap (coSingletons U) := by
  intro C hC D hD hCD
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hC
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hD
  have hab : a ≠ b := by
    intro e
    exact hCD (congrArg (fun x => U.erase x) e)
  have hbE : b ∈ U.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
  have hn : ((U.erase a).erase b).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem hbE, card_erase_of_mem ha]
    omega
  obtain ⟨c, hc⟩ := hn
  have hca : c ∈ U.erase a := (mem_erase.mp hc).2
  have hcb : c ∈ U.erase b :=
    mem_erase.mpr ⟨(mem_erase.mp hc).1, (mem_erase.mp hca).2⟩
  refine ⟨⟨c, mem_inter.mpr ⟨hca, hcb⟩⟩, ?_, ?_⟩
  · intro sub
    exact (notMem_erase b U) (sub hbE)
  · intro sub
    exact (notMem_erase a U) (sub (mem_erase.mpr ⟨hab, ha⟩))

theorem sharp_overlapNumber {U : Finset α} (hU : 3 ≤ U.card) :
    overlapNumber (sharpClusters U) = U.card := by
  classical
  apply le_antisymm
  · unfold overlapNumber
    apply Finset.sup_le
    intro F hF
    have hsub := mem_powerset.mp (mem_filter.mp hF).1
    have hpair := (mem_filter.mp hF).2
    by_cases hsmall : F.card ≤ 1
    · omega
    have hFC : F ⊆ coSingletons U := by
      intro C hC
      have hn : (F.erase C).Nonempty := by
        apply card_pos.mp
        rw [card_erase_of_mem hC]
        omega
      obtain ⟨D, hD⟩ := hn
      have hDF : D ∈ F := (mem_erase.mp hD).2
      have hCD : C ≠ D := (mem_erase.mp hD).1.symm
      have hov := hpair C hC D hDF hCD
      have hDU : D ⊆ U := sharp_cluster_subset (hsub hDF)
      rcases mem_insert.mp (hsub hC) with rfl | hCdef
      · exact False.elim (hov.2.2 hDU)
      rcases mem_union.mp hCdef with hco | hsing
      · exact hco
      · obtain ⟨x, _, rfl⟩ := mem_image.mp hsing
        obtain ⟨y, hy⟩ := hov.1
        have hyx : y = x := mem_singleton.mp (mem_inter.mp hy).1
        have hxD : x ∈ D := hyx ▸ (mem_inter.mp hy).2
        exact False.elim (hov.2.1 (singleton_subset_iff.mpr hxD))
    simpa only [coSingletons_card] using card_le_card hFC
  · rw [← coSingletons_card U]
    apply clique_card_le
    · intro C hC
      exact mem_insert_of_mem (mem_union_left _ hC)
    · exact coSingletons_overlap hU

theorem sharp_root_iff {U A : Finset α} (hU : 3 ≤ U.card) :
    RootLCA U (sharpClusters U) A ↔ A = U := by
  constructor
  · rintro ⟨_, hAU, hroot⟩
    apply subset_antisymm hAU
    intro x hxU
    by_contra hxA
    have hsub : A ⊆ U.erase x := by
      intro a ha
      refine mem_erase.mpr ⟨?_, hAU ha⟩
      intro e
      exact hxA (e ▸ ha)
    have hmem : U.erase x ∈ sharpClusters U :=
      mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨x, hxU, rfl⟩))
    have heq := hroot _ hmem hsub
    have hxErase : x ∈ U.erase x := by simpa only [heq] using hxU
    exact (notMem_erase _ _) hxErase
  · rintro rfl
    refine ⟨card_pos.mp (by omega), Subset.refl _, ?_⟩
    intro C hC hUC
    exact subset_antisymm (sharp_cluster_subset hC) hUC

/-! A formal bridge to the actual reachability partial order of the Hasse DAG.
The vertices are the clusters, ordered by inclusion; all observed labels are
its actual minimal vertices, and every minimal vertex is one of these labels.
The Hasse graph adds only cover arcs and therefore has this exact order. -/

section Hasse
variable {U : Finset α} {F : Finset (Finset α)}
variable (hsub : ∀ C ∈ F, C ⊆ U) (hn : ∀ C ∈ F, C.Nonempty)
variable (hs : ∀ x ∈ U, ({x} : Finset α) ∈ F)

def singletonLabel (x : {x // x ∈ U}) : {C // C ∈ F} :=
  ⟨{x.1}, hs x.1 x.2⟩

include hn in
theorem singletonLabel_isLeaf (x : {x // x ∈ U}) : IsLeaf (singletonLabel hs x) := by
  intro w hw
  obtain ⟨z, hz⟩ := hn w.1 w.2
  have hzx : z = x.1 := mem_singleton.mp (hw hz)
  apply Subtype.ext
  exact Finset.Subset.antisymm hw (singleton_subset_iff.mpr (hzx ▸ hz))

include hsub hn in
theorem every_leaf_is_label (w : {C // C ∈ F}) (hw : IsLeaf w) :
    ∃ x : {x // x ∈ U}, singletonLabel hs x = w := by
  obtain ⟨z, hz⟩ := hn w.1 w.2
  let x : {x // x ∈ U} := ⟨z, hsub w.1 w.2 hz⟩
  refine ⟨x, hw _ ?_⟩
  exact singleton_subset_iff.mpr hz

theorem label_common_iff (A : Finset {x // x ∈ U}) (w : {C // C ∈ F}) :
    CommonAncestor (A.image (singletonLabel hs)) w ↔
      A.image (fun x => x.1) ⊆ w.1 := by
  constructor
  · intro h a ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    have hxw := h _ (mem_image.mpr ⟨x, hx, rfl⟩)
    exact hxw (mem_singleton_self _)
  · intro h w' hw'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hw'
    exact singleton_subset_iff.mpr (h (mem_image.mpr ⟨x, hx, rfl⟩))

include hsub in
theorem hasse_root_semantics (hU : U ∈ F) (A : Finset {x // x ∈ U})
    (hA : A.Nonempty) :
    IsUniqueLCA (A.image (singletonLabel hs)) (⟨U, hU⟩ : {C // C ∈ F}) ↔
      RootLCA U F (A.image (fun x => x.1)) := by
  constructor
  · intro h
    refine ⟨hA.image _, ?_, ?_⟩
    · intro x hx
      obtain ⟨a, _, rfl⟩ := mem_image.mp hx
      exact a.2
    · intro C hC hAC
      have hca := (label_common_iff hs A (⟨C, hC⟩ : {C // C ∈ F})).mpr hAC
      have hUC := h.2 ⟨C, hC⟩ hca
      exact subset_antisymm (hsub C hC) hUC
  · intro h
    refine ⟨?_, ?_⟩
    · exact (label_common_iff hs A (⟨U, hU⟩ : {C // C ∈ F})).mpr h.2.1
    · intro w hw
      have heq := h.2.2 w.1 w.2 ((label_common_iff hs A w).mp hw)
      change U ⊆ w.1
      rw [heq]

end Hasse
end LCAWitness
