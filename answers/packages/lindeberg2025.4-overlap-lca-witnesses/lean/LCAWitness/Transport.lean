import LCAWitness.Sharp

namespace LCAWitness
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem injective_image_subset (f : α → β) (hf : Function.Injective f)
    (C D : Finset α) : C.image f ⊆ D.image f ↔ C ⊆ D := by
  constructor
  · intro h a ha
    obtain ⟨b, hb, heq⟩ := mem_image.mp (h (mem_image.mpr ⟨a, ha, rfl⟩))
    simpa only [hf heq] using hb
  · intro h b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨a, h ha, rfl⟩

theorem injective_image_overlap (f : α → β) (hf : Function.Injective f)
    (C D : Finset α) : Overlap (C.image f) (D.image f) ↔ Overlap C D := by
  have hn : ((C.image f) ∩ (D.image f)).Nonempty ↔ (C ∩ D).Nonempty := by
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨x, hx, heq⟩ := mem_image.mp (mem_inter.mp hb).1
      obtain ⟨y, hy, heq'⟩ := mem_image.mp (mem_inter.mp hb).2
      have hxy : x = y := hf (heq.trans heq'.symm)
      exact ⟨x, mem_inter.mpr ⟨hx, by simpa only [hxy] using hy⟩⟩
    · rintro ⟨x, hx⟩
      exact ⟨f x, mem_inter.mpr
        ⟨mem_image.mpr ⟨x, (mem_inter.mp hx).1, rfl⟩,
         mem_image.mpr ⟨x, (mem_inter.mp hx).2, rfl⟩⟩⟩
  simp only [Overlap, hn, injective_image_subset f hf]

theorem injective_image_overlapNumber (f : α → β) (hf : Function.Injective f)
    (F : Finset (Finset α)) :
    overlapNumber (F.image (fun C => C.image f)) = overlapNumber F := by
  classical
  let lift : Finset α → Finset β := fun C => C.image f
  have hi : Function.Injective lift := by
    intro C D heq
    apply subset_antisymm
    · apply (injective_image_subset f hf C D).mp
      exact le_of_eq heq
    · apply (injective_image_subset f hf D C).mp
      exact le_of_eq heq.symm
  apply le_antisymm
  · unfold overlapNumber
    apply Finset.sup_le
    intro Q hQ
    have hQF : Q ⊆ F.image lift := mem_powerset.mp (mem_filter.mp hQ).1
    have hQpair := (mem_filter.mp hQ).2
    let P := F.filter (fun C => lift C ∈ Q)
    have hPQ : P.image lift = Q := by
      apply subset_antisymm
      · intro D hD
        obtain ⟨C, hC, rfl⟩ := mem_image.mp hD
        exact (mem_filter.mp hC).2
      · intro D hD
        obtain ⟨C, hC, rfl⟩ := mem_image.mp (hQF hD)
        exact mem_image.mpr ⟨C, mem_filter.mpr ⟨hC, hD⟩, rfl⟩
    have hpairs : PairwiseOverlap P := by
      intro C hC D hD hne
      apply (injective_image_overlap f hf C D).mp
      exact hQpair _ (mem_filter.mp hC).2 _ (mem_filter.mp hD).2
        (fun e => hne (hi e))
    have low := clique_card_le (filter_subset _ F) hpairs
    have hcard : P.card = Q.card := by
      rw [← hPQ, card_image_of_injective _ hi]
    change Q.card ≤ overlapNumber F
    exact hcard ▸ low
  · unfold overlapNumber
    apply Finset.sup_le
    intro P hP
    have hPF := mem_powerset.mp (mem_filter.mp hP).1
    have hPpair := (mem_filter.mp hP).2
    have hsub : P.image lift ⊆ F.image lift := image_subset_image hPF
    have hpairs : PairwiseOverlap (P.image lift) := by
      intro C hC D hD hne
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hC
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hD
      apply (injective_image_overlap f hf A B).mpr
      exact hPpair A hA B hB (fun e => hne (congrArg lift e))
    have low := clique_card_le hsub hpairs
    change P.card ≤ overlapNumber (F.image lift)
    exact (card_image_of_injective _ hi) ▸ low

section FullHasse
variable [Fintype α]
variable {F : Finset (Finset α)}
variable (hn : ∀ C ∈ F, C.Nonempty) (hs : ∀ x, ({x} : Finset α) ∈ F)

def fullSingleton (x : α) : {C // C ∈ F} := ⟨{x}, hs x⟩

theorem fullSingleton_injective : Function.Injective (fullSingleton hs) := by
  intro x y h
  have hval := congrArg (fun z : {C // C ∈ F} => z.1) h
  simpa only [fullSingleton, singleton_inj] using hval

include hn in
theorem fullSingleton_isLeaf (x : α) : IsLeaf (fullSingleton hs x) := by
  intro w hw
  obtain ⟨z, hz⟩ := hn w.1 w.2
  have hzx : z = x := mem_singleton.mp (hw hz)
  apply Subtype.ext
  exact Finset.Subset.antisymm hw (singleton_subset_iff.mpr (hzx ▸ hz))

include hn in
theorem fullHasse_cluster (w : {C // C ∈ F}) :
    cluster w = w.1.image (fullSingleton hs) := by
  classical
  ext z
  constructor
  · intro hz
    have hleaf := (mem_cluster_iff.mp hz).1
    have hzw := (mem_cluster_iff.mp hz).2
    obtain ⟨x, hx⟩ := hn z.1 z.2
    have hlabel : fullSingleton hs x = z :=
      hleaf _ (singleton_subset_iff.mpr hx)
    exact mem_image.mpr ⟨x, hzw hx, hlabel⟩
  · intro hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact mem_cluster_iff.mpr ⟨fullSingleton_isLeaf hn hs x, singleton_subset_iff.mpr hx⟩

include hn in
theorem fullHasse_clusters : clusters (V := {C // C ∈ F}) =
    F.image (fun C => C.image (fullSingleton hs)) := by
  classical
  ext C
  constructor
  · intro h
    obtain ⟨w, _, rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨w.1, w.2, (fullHasse_cluster hn hs w).symm⟩
  · intro h
    obtain ⟨D, hD, rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨⟨D, hD⟩, mem_univ _, fullHasse_cluster hn hs ⟨D, hD⟩⟩

include hn hs in
theorem fullHasse_overlapNumber :
    overlapNumber (clusters (V := {C // C ∈ F})) = overlapNumber F := by
  rw [fullHasse_clusters hn hs]
  exact injective_image_overlapNumber _ (fullSingleton_injective hs) F

theorem fullHasse_root_iff (hU : (univ : Finset α) ∈ F) (A : Finset α)
    (hA : A.Nonempty) :
    IsUniqueLCA (A.image (fullSingleton hs)) (⟨univ, hU⟩ : {C // C ∈ F}) ↔
      RootLCA univ F A := by
  have hca (w : {C // C ∈ F}) :
      CommonAncestor (A.image (fullSingleton hs)) w ↔ A ⊆ w.1 := by
    constructor
    · intro h x hx
      exact h _ (mem_image.mpr ⟨x, hx, rfl⟩) (mem_singleton_self x)
    · intro h w' hw'
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hw'
      exact singleton_subset_iff.mpr (h hx)
  constructor
  · intro h
    refine ⟨hA, subset_univ _, ?_⟩
    intro C hC hAC
    have hUC := h.2 ⟨C, hC⟩ ((hca ⟨C, hC⟩).mpr hAC)
    exact subset_antisymm (subset_univ _) hUC
  · intro h
    refine ⟨(hca ⟨univ, hU⟩).mpr (subset_univ _), ?_⟩
    intro w hw
    have eq := h.2.2 w.1 w.2 ((hca w).mp hw)
    change univ ⊆ w.1
    rw [eq]

theorem fullHasse_root_lca_iff (hU : (univ : Finset α) ∈ F)
    (A : Finset {C // C ∈ F}) :
    IsLCA A (⟨univ, hU⟩ : {C // C ∈ F}) ↔
      IsUniqueLCA A (⟨univ, hU⟩ : {C // C ∈ F}) := by
  constructor
  · intro h
    exact ⟨h.1, fun w hw => h.2 w hw (subset_univ _)⟩
  · intro h
    exact ⟨h.1, fun w hw _ => h.2 w hw⟩

end FullHasse

section SharpSourceModel
variable [Fintype α]

theorem sharp_hasse_overlapNumber (h : 3 ≤ Fintype.card α) :
    overlapNumber (clusters (V := {C // C ∈ sharpClusters (univ : Finset α)})) =
      Fintype.card α := by
  classical
  have hU : 3 ≤ (univ : Finset α).card := by simpa using h
  have hn : ∀ C ∈ sharpClusters (univ : Finset α), C.Nonempty :=
    fun _ hC => sharp_cluster_nonempty hU hC
  have hs : ∀ x : α, ({x} : Finset α) ∈ sharpClusters univ := by
    intro x
    exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨x, mem_univ _, rfl⟩))
  rw [fullHasse_overlapNumber hn hs, sharp_overlapNumber hU]
  simp

/-- Source-model sharpness: there is one root whose only nonempty LCA leaf
witness is the entire leaf set, and that set is also a unique-LCA witness. -/
theorem sharp_hasse_witness (h : 3 ≤ Fintype.card α) :
    ∃ (v : {C // C ∈ sharpClusters (univ : Finset α)})
      (W : Finset {C // C ∈ sharpClusters (univ : Finset α)}),
      LeafWitness true v W ∧ W.card = Fintype.card α ∧
      ∀ A, LeafWitness false v A → A = W := by
  classical
  let U : Finset α := univ
  let F := sharpClusters U
  have hU : 3 ≤ U.card := by simpa [U] using h
  have hn : ∀ C ∈ F, C.Nonempty := fun _ hC => sharp_cluster_nonempty hU hC
  have hs : ∀ x : α, ({x} : Finset α) ∈ F := by
    intro x
    exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨x, mem_univ _, rfl⟩))
  have hroot : U ∈ F := mem_insert_self _ _
  let r : {C // C ∈ F} := ⟨U, hroot⟩
  let f := fullSingleton hs
  let W := U.image f
  have hi : Function.Injective f := fullSingleton_injective hs
  have hUne : U.Nonempty := card_pos.mp (by omega)
  have hWroot : IsUniqueLCA W r :=
    (fullHasse_root_iff hs hroot U hUne).mpr ((sharp_root_iff hU).mpr rfl)
  have hW : LeafWitness true r W := by
    refine ⟨hUne.image _, ?_, hWroot⟩
    intro a ha
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    exact fullSingleton_isLeaf hn hs x
  refine ⟨r, W, hW, ?_, ?_⟩
  · dsimp [W]
    rw [card_image_of_injective _ hi]
    simp [U]
  · intro A hA
    have hAr : A ⊆ cluster r := subset_cluster_iff.mpr ⟨hA.2.1, hA.2.2.1⟩
    have hAW : A ⊆ W := by
      simpa only [fullHasse_cluster hn hs r] using hAr
    let B := U.filter (fun x => f x ∈ A)
    have hBA : B.image f = A := by
      apply subset_antisymm
      · intro a ha
        obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
        exact (mem_filter.mp hx).2
      · intro a ha
        obtain ⟨x, hx, heq⟩ := mem_image.mp (hAW ha)
        exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, by simpa only [heq] using ha⟩, heq⟩
    have hBne : B.Nonempty := by
      obtain ⟨a, ha⟩ := hA.1
      have hm : a ∈ B.image f := by simpa only [hBA] using ha
      obtain ⟨x, hx, _⟩ := mem_image.mp hm
      exact ⟨x, hx⟩
    have huniq : IsUniqueLCA (B.image f) r := by
      rw [hBA]
      exact (fullHasse_root_lca_iff hroot A).mp hA.2.2
    have hBroot := (fullHasse_root_iff hs hroot B hBne).mp huniq
    have hBU : B = U := (sharp_root_iff hU).mp hBroot
    rw [← hBA, hBU]

end SharpSourceModel
end LCAWitness
