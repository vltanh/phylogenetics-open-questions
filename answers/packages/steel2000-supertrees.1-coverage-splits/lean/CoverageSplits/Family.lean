module

public import CoverageSplits.Invariance

@[expose] public section

namespace CoverageSplits

open Function

variable {r m : ℕ}

@[simp] private theorem inl_mem_prefix (a : Fin r) (k : ℕ) :
    Sum.inl a ∈ sharedPrefix r m k ↔ a.val < k := by
  simp only [sharedPrefix, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x,h,hx⟩
    exact (Sum.inl.inj hx) ▸ h
  · exact fun h => ⟨a,h,rfl⟩

@[simp] private theorem inr_not_mem_prefix (a : Fin m × Bool) (k : ℕ) :
    Sum.inr a ∉ sharedPrefix r m k := by
  simp [sharedPrefix, Finset.mem_map, Function.Embedding.inl]

@[simp] private theorem inl_not_mem_outside (a : Fin r) (i : Fin m) :
    Sum.inl a ∉ outsidePair r m i := by
  simp [outsidePair]

@[simp] private theorem inr_mem_outside (i j : Fin m) (b : Bool) :
    Sum.inr (j,b) ∈ outsidePair r m i ↔ i = j := by
  rw [outsidePair,Finset.mem_map]
  constructor
  · rintro ⟨x,_,hx⟩
    exact (Prod.mk.inj (Sum.inr.inj hx)).1
  · rintro rfl
    exact ⟨b,Finset.mem_univ _,rfl⟩

@[simp] private theorem inl_mem_chain (a : Fin r) (i : Fin m) :
    Sum.inl a ∈ chainLeaves r m i := by
  simp [chainLeaves,a.isLt]

@[simp] private theorem inr_mem_chain (i j : Fin m) (b : Bool) :
    Sum.inr (j,b) ∈ chainLeaves r m i ↔ i = j := by
  simp [chainLeaves]

private theorem prefixes_mono {k l : ℕ} (h : k ≤ l) :
    sharedPrefix r m k ⊆ sharedPrefix r m l := by
  intro a ha
  cases a with
  | inl a =>
    simpa using ((inl_mem_prefix (m := m) a k).mp ha).trans_le h
  | inr b => exact False.elim ((inr_not_mem_prefix (r := r) b k) ha)

private theorem prefix_card {k : ℕ} (hk : k ≤ r) :
    (sharedPrefix r m k).card = k := by
  have eq : ((Finset.univ : Finset (Fin r)).filter fun a => a.val < k) =
      (Finset.univ : Finset (Fin k)).map (Fin.castLEEmb hk) := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · intro ha
      exact ⟨⟨a.val,ha⟩,Fin.ext rfl⟩
    · rintro ⟨b,rfl⟩
      exact b.isLt
  simp [sharedPrefix, eq]

private theorem outside_card (i : Fin m) : (outsidePair r m i).card = 2 := by
  simp [outsidePair]

private theorem prefix_outside_disjoint (k : ℕ) (i : Fin m) :
    Disjoint (sharedPrefix r m k) (outsidePair r m i) := by
  refine Finset.disjoint_left.mpr fun a ha hb => ?_
  cases a with
  | inl a => exact inl_not_mem_outside a i hb
  | inr a => exact inr_not_mem_prefix a k ha

private theorem chain_card (i : Fin m) : (chainLeaves r m i).card = r + 2 := by
  rw [chainLeaves,Finset.card_union_of_disjoint (prefix_outside_disjoint r i),
    prefix_card le_rfl, outside_card]

private theorem prefix_sub_chain (i : Fin m) {k : ℕ} (hk : k ≤ r) :
    sharedPrefix r m k ⊆ chainLeaves r m i :=
  (prefixes_mono hk).trans Finset.subset_union_left

private theorem prefix_valid (i : Fin m) {k : ℕ} (hlo : 2 ≤ k) (hhi : k ≤ r) :
    Nontrivial (chainLeaves r m i) (sharedPrefix r m k) := by
  refine ⟨prefix_sub_chain i hhi, by simpa [prefix_card hhi] using hlo,?_⟩
  have hSub : outsidePair r m i ⊆ chainLeaves r m i \ sharedPrefix r m k :=
    fun a ha => Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ha,
      fun hk => Finset.disjoint_left.mp (prefix_outside_disjoint k i) hk ha⟩
  simpa [outside_card] using Finset.card_le_card hSub

private theorem chain_prefixWitness (i : Fin m) {k : ℕ} (hk : k ∈ Finset.Icc 2 r) :
    sharedPrefix r m k ∈ (chainSource r m i).cuts :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk)

private theorem chain_is_valid (hr : 2 ≤ r) (i : Fin m) : (chainSource r m i).Valid := by
  change (chainLeaves r m i).Nonempty ∧
    (∀ A ∈ (chainSource r m i).cuts, Nontrivial (chainLeaves r m i) A ∧
      chainLeaves r m i \ A ∈ (chainSource r m i).cuts) ∧
    ∀ A ∈ (chainSource r m i).cuts, ∀ B ∈ (chainSource r m i).cuts,
      Compatible (chainLeaves r m i) A B
  refine ⟨⟨Sum.inl ⟨0,by omega⟩,inl_mem_chain _ i⟩,?_,?_⟩
  · intro A hA
    rcases Finset.mem_union.mp hA with h | h
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hk
      exact ⟨prefix_valid i hl hu,Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hk))⟩
    · obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hk
      have hN := prefix_valid (m := m) i hl hu
      rw [Finset.sdiff_sdiff_eq_self hN.1]
      refine ⟨⟨Finset.sdiff_subset,hN.2.2,?_⟩,chain_prefixWitness i hk⟩
      rw [Finset.sdiff_sdiff_eq_self hN.1]
      exact hN.2.1
  · intro A hA B hB
    have hBasic (k j : ℕ) :
        Compatible (chainLeaves r m i) (sharedPrefix r m k) (sharedPrefix r m j) := by
      rcases le_total k j with h | h
      · exact Or.inr (Or.inl (prefixes_mono h))
      · exact Or.inr (Or.inr (Or.inl (prefixes_mono h)))
    have hPick (S : Finset (PatchTaxon r m)) (hS : S ∈ (chainSource r m i).cuts) :
        ∃ k ∈ Finset.Icc 2 r, S = sharedPrefix r m k ∨
          S = chainLeaves r m i \ sharedPrefix r m k := by
      rcases Finset.mem_union.mp hS with h | h
      · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
        exact ⟨k,hk,Or.inl rfl⟩
      · obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hB
        exact ⟨k,hk,Or.inr rfl⟩
    obtain ⟨k,hk,hAeq⟩ := hPick A hA
    obtain ⟨j,hj,hBeq⟩ := hPick B hB
    have hAS : sharedPrefix r m k ⊆ chainLeaves r m i :=
      prefix_sub_chain i (Finset.mem_Icc.mp hk).2
    have hBS : sharedPrefix r m j ⊆ chainLeaves r m i :=
      prefix_sub_chain i (Finset.mem_Icc.mp hj).2
    have hForA : A ⊆ chainLeaves r m i ∧ Compatible (chainLeaves r m i) A (sharedPrefix r m j) := by
      rcases hAeq with rfl | rfl
      · exact ⟨hAS,hBasic k j⟩
      · exact ⟨Finset.sdiff_subset,(compatible_compl_left hAS hBS).mpr (hBasic k j)⟩
    rcases hBeq with rfl | rfl
    · exact hForA.2
    · exact (compatible_compl_right hForA.1 hBS).mpr hForA.2

private def patchProfile (r m : ℕ) := (List.finRange m).map (chainSource r m)

private theorem chain_in_profile (i : Fin m) : chainSource r m i ∈ patchProfile r m :=
  List.mem_map_of_mem (by simp)

private theorem elem_profile {T : Source (PatchTaxon r m)} (hT : T ∈ patchProfile r m) :
    ∃ i : Fin m, chainSource r m i = T :=
  (List.mem_map.mp hT).imp fun _ h => h.2

private theorem other_source (hm : 2 ≤ m) (i : Fin m) : ∃ j : Fin m, j ≠ i := by
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  by_cases hi : a = i
  · exact ⟨b,fun h => (by decide : (1 : ℕ) ≠ 0) (congrArg Fin.val (h.trans hi.symm))⟩
  · exact ⟨a,hi⟩

private theorem patch_union (hm : 2 ≤ m) : LeafUnion (patchProfile r m) = Finset.univ := by
  ext a
  simp only [Finset.mem_univ, iff_true]
  apply mem_leafUnion.mpr
  cases a with
  | inl a =>
    let i : Fin m := ⟨0,by omega⟩
    exact ⟨chainSource r m i,chain_in_profile i,inl_mem_chain _ i⟩
  | inr a =>
    rcases a with ⟨i,b⟩
    exact ⟨chainSource r m i,chain_in_profile i,(inr_mem_chain i i b).mpr rfl⟩

private theorem chain_missing (hm : 2 ≤ m) (i : Fin m) :
    (chainSource r m i).leaves ≠ LeafUnion (patchProfile r m) := by
  obtain ⟨j,hj⟩ := other_source hm i
  intro h
  rw [patch_union hm] at h
  have : (Sum.inr (j,false) : PatchTaxon r m) ∈ (chainSource r m i).leaves := h ▸ Finset.mem_univ _
  exact hj ((inr_mem_chain i j false).mp this).symm


private theorem cohort_shared (hm : 2 ≤ m) (a : Fin r) :
    Cohort (patchProfile r m) (Sum.inl a) = sharedPrefix r m r := by
  ext b
  rw [mem_cohort,patch_union hm]
  simp only [Finset.mem_univ,true_and]
  cases b with
  | inl b =>
    rw [inl_mem_prefix]
    refine ⟨fun _ => b.isLt,fun _ T hT => ?_⟩
    obtain ⟨i,rfl⟩ := elem_profile hT
    exact iff_of_true (inl_mem_chain b i) (inl_mem_chain a i)
  | inr b =>
    rcases b with ⟨i,b⟩
    refine (iff_false_intro fun h => ?_).trans (iff_false_intro (inr_not_mem_prefix (r := r) (i,b) r)).symm
    obtain ⟨j,hj⟩ := other_source hm i
    exact hj ((inr_mem_chain j i b).mp ((h _ (chain_in_profile j)).mpr (inl_mem_chain a j)))

private theorem cohort_outside (hm : 2 ≤ m) (i : Fin m) (a : Bool) :
    Cohort (patchProfile r m) (Sum.inr (i,a)) = outsidePair r m i := by
  ext b
  rw [mem_cohort,patch_union hm]
  simp only [Finset.mem_univ,true_and]
  cases b with
  | inl b =>
    refine (iff_false_intro fun h => ?_).trans (iff_false_intro (inl_not_mem_outside b i)).symm
    obtain ⟨j,hj⟩ := other_source hm i
    exact hj ((inr_mem_chain j i a).mp ((h _ (chain_in_profile j)).mp (inl_mem_chain b j)))
  | inr b =>
    rcases b with ⟨j,b⟩
    rw [inr_mem_outside]
    refine ⟨fun h => ?_,fun h T hT => ?_⟩
    · exact (inr_mem_chain i j b).mp
        ((h _ (chain_in_profile i)).mpr ((inr_mem_chain i i a).mpr rfl))
    · subst j
      obtain ⟨k,rfl⟩ := elem_profile hT
      exact (inr_mem_chain k i b).trans (inr_mem_chain k i a).symm

private theorem shared_compl (i : Fin m) :
    chainLeaves r m i \ sharedPrefix r m r = outsidePair r m i := by
  ext a
  cases a with
  | inl a => simp [a.isLt]
  | inr a => rcases a with ⟨j,b⟩; simp

private theorem outside_compl (i : Fin m) :
    chainLeaves r m i \ outsidePair r m i = sharedPrefix r m r := by
  ext a
  cases a with
  | inl a => simp [a.isLt]
  | inr a => rcases a with ⟨j,b⟩; simp

private theorem shared_proper (i : Fin m) :
    sharedPrefix r m r ⊂ chainLeaves r m i := by
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.subset_union_left, fun h => ?_⟩
  exact inr_not_mem_prefix (i,false) r (h ▸ (inr_mem_chain i i false).mpr rfl)

private theorem outside_proper (hr : 2 ≤ r) (i : Fin m) :
    outsidePair r m i ⊂ chainLeaves r m i := by
  apply Finset.ssubset_iff_subset_ne.mpr
  let a : Fin r := ⟨0,by omega⟩
  refine ⟨Finset.subset_union_right, fun h => ?_⟩
  exact inl_not_mem_outside a i (h ▸ inl_mem_chain a i)

private theorem selected_from_side (hm : 2 ≤ m) {A : Finset (PatchTaxon r m)}
    (hW : Witnessed (patchProfile r m) A) (hC : ClassSide (patchProfile r m) A) :
    Selected (patchProfile r m) A := by
  obtain ⟨T,hT,hI⟩ := hW.1
  have hA : A ⊆ LeafUnion (patchProfile r m) := by rw [patch_union hm]; exact Finset.subset_univ _
  exact ⟨⟨hA,hI.1.trans (Finset.card_le_card Finset.inter_subset_left),hI.2.trans
    (Finset.card_le_card (Finset.sdiff_subset_sdiff_left A (leaves_subset hT)))⟩,
    hW,Or.inr (Or.inl hC)⟩

private theorem prefix_selected (hr : 2 ≤ r) (hm : 2 ≤ m) {k : ℕ} (hk : k ∈ Finset.Icc 2 r) :
    Selected (patchProfile r m) (sharedPrefix r m k) := by
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hk
  let i : Fin m := ⟨0,by omega⟩
  have hI (j : Fin m) : sharedPrefix r m k ∩ (chainSource r m j).leaves = sharedPrefix r m k :=
    Finset.inter_eq_left.mpr (prefix_sub_chain j hhi)
  apply selected_from_side hm
  · refine ⟨⟨chainSource r m i,chain_in_profile i,?_⟩,?_⟩
    · rw [Informative,hI]
      exact (prefix_valid i hlo hhi).2
    · intro T hT _
      obtain ⟨j,rfl⟩ := elem_profile hT
      rw [hI]
      exact chain_prefixWitness j hk
  · let a : Fin r := ⟨0,by omega⟩
    refine ⟨Sum.inl a,by rw [patch_union hm]; exact Finset.mem_univ _,?_,
      chainSource r m i,chain_in_profile i,?_⟩
    · rw [cohort_shared hm]
      exact prefixes_mono hhi
    · rw [cohort_shared hm]
      exact shared_proper i

private theorem pair_selected (hr : 2 ≤ r) (hm : 2 ≤ m) (i : Fin m) :
    Selected (patchProfile r m) (outsidePair r m i) := by
  have hI : outsidePair r m i ∩ (chainSource r m i).leaves = outsidePair r m i :=
    Finset.inter_eq_left.mpr Finset.subset_union_right
  apply selected_from_side hm
  · refine ⟨⟨chainSource r m i,chain_in_profile i,?_⟩,?_⟩
    · change 2 ≤ (outsidePair r m i ∩ (chainSource r m i).leaves).card ∧
        2 ≤ (chainLeaves r m i \ outsidePair r m i).card
      simpa [hI,outside_card,outside_compl,prefix_card le_rfl] using hr
    · intro T hT hN
      obtain ⟨j,rfl⟩ := elem_profile hT
      by_cases hji : j = i
      · subst j
        rw [hI,← shared_compl i]
        exact Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hr,le_rfl⟩)))
      · exfalso
        have hD : Disjoint (outsidePair r m i) (chainSource r m j).leaves := by
          refine Finset.disjoint_left.mpr fun a hA hB => ?_
          cases a with
          | inl a => exact inl_not_mem_outside a i hA
          | inr a =>
            rcases a with ⟨k,b⟩
            exact hji (((inr_mem_chain j k b).mp hB).trans ((inr_mem_outside i k b).mp hA).symm)
        simpa [Finset.disjoint_iff_inter_eq_empty.mp hD] using hN.1
  · refine ⟨Sum.inr (i,false),by rw [patch_union hm]; exact Finset.mem_univ _,?_,
      chainSource r m i,chain_in_profile i,?_⟩
    · rw [cohort_outside hm]
    · rw [cohort_outside hm]
      exact outside_proper hr i


private def familySides (r m : ℕ) : Finset (Finset (PatchTaxon r m)) :=
  chainPrefixes r m ∪ (Finset.univ : Finset (Fin m)).image (outsidePair r m)

private theorem selected_class_side_mem (hm : 2 ≤ m) {A : Finset (PatchTaxon r m)}
    (hS : Selected (patchProfile r m) A) (hC : ClassSide (patchProfile r m) A) :
    A ∈ familySides r m := by
  obtain ⟨c,_,hSub,-⟩ := hC
  cases c with
  | inr a =>
    rcases a with ⟨i,b⟩
    rw [cohort_outside hm] at hSub
    have hEq : A = outsidePair r m i := Finset.eq_of_subset_of_card_le hSub
      (by rw [outside_card]; exact hS.1.2.1)
    exact Finset.mem_union_right _ (hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
  | inl a =>
    rw [cohort_shared hm] at hSub
    obtain ⟨T,hT,hI⟩ := hS.2.1.1
    obtain ⟨i,rfl⟩ := elem_profile hT
    have hCut := hS.2.1.2 _ hT hI
    have hInter : A ∩ (chainSource r m i).leaves = A :=
      Finset.inter_eq_left.mpr (hSub.trans Finset.subset_union_left)
    rw [hInter] at hCut
    rcases Finset.mem_union.mp hCut with h | h
    · exact Finset.mem_union_left _ h
    · obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hB
      exfalso
      exact inr_not_mem_prefix (i,false) r (hSub (Finset.mem_sdiff.mpr
        ⟨(inr_mem_chain i i false).mpr rfl,inr_not_mem_prefix (i,false) k⟩))

private theorem all_chain_valid (hr : 2 ≤ r) :
    ∀ T ∈ patchProfile r m, T.Valid := by
  intro T hT
  obtain ⟨i,rfl⟩ := elem_profile hT
  exact chain_is_valid hr i

private theorem family_selected (hr : 2 ≤ r) (hm : 2 ≤ m) {A : Finset (PatchTaxon r m)}
    (h : A ∈ familySides r m) : Selected (patchProfile r m) A := by
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
    exact prefix_selected hr hm hk
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact pair_selected hr hm i

private theorem family_cuts (hr : 2 ≤ r) (hm : 2 ≤ m) :
    (supertree (patchProfile r m)).cuts = familySides r m ∪
      (familySides r m).image (fun A => LeafUnion (patchProfile r m) \ A) := by
  ext A
  rw [mem_supertree]
  constructor
  · intro h
    rcases h.2.2 with hFull | hC | hC
    · let i : Fin m := ⟨0,by omega⟩
      exact (chain_missing hm i (hFull _ (chain_in_profile i))).elim
    · exact Finset.mem_union_left _ (selected_class_side_mem hm h hC)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨_,selected_class_side_mem hm (selected_compl (all_chain_valid hr) h) hC,?_⟩)
      exact Finset.sdiff_sdiff_eq_self h.1.1
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · exact family_selected hr hm h
    · obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp h
      exact selected_compl (all_chain_valid hr) (family_selected hr hm hB)

private theorem not_family_two_pairs {A : Finset (PatchTaxon r m)} {i j : Fin m}
    (hij : i ≠ j) (hi : Sum.inr (i,false) ∈ A) (hj : Sum.inr (j,false) ∈ A) :
    A ∉ familySides r m := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
    exact inr_not_mem_prefix (i,false) k hi
  · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
    exact hij (((inr_mem_outside k i false).mp hi).symm.trans ((inr_mem_outside k j false).mp hj))

private theorem not_family_mixed {A : Finset (PatchTaxon r m)} {a : Fin r} {i : Fin m}
    (ha : Sum.inl a ∈ A) (hi : Sum.inr (i,false) ∈ A) :
    A ∉ familySides r m := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
    exact inr_not_mem_prefix (i,false) k hi
  · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
    exact inl_not_mem_outside a k ha

private theorem family_disjoint (hr : 2 ≤ r) (hm : 2 ≤ m) :
    Disjoint (familySides r m)
      ((familySides r m).image (fun A => LeafUnion (patchProfile r m) \ A)) := by
  apply Finset.disjoint_left.mpr
  intro A hA hB
  obtain ⟨B,hSide,rfl⟩ := Finset.mem_image.mp hB
  rw [patch_union hm] at hA
  rcases Finset.mem_union.mp hSide with h | h
  · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
    let i : Fin m := ⟨0,by omega⟩
    obtain ⟨j,hj⟩ := other_source hm i
    exact not_family_two_pairs hj
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,inr_not_mem_prefix (j,false) k⟩)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,inr_not_mem_prefix (i,false) k⟩) hA
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨j,hj⟩ := other_source hm i
    let a : Fin r := ⟨0,by omega⟩
    exact not_family_mixed (a := a) (i := j)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,inl_not_mem_outside a i⟩)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => hj ((inr_mem_outside i j false).mp h).symm⟩) hA

private theorem family_card (hr : 2 ≤ r) : (familySides r m).card = r + m - 1 := by
  have hD : Disjoint (chainPrefixes r m)
      ((Finset.univ : Finset (Fin m)).image (outsidePair r m)) := by
    apply Finset.disjoint_left.mpr
    intro A hA hB
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hB
    exact inr_not_mem_prefix (i,false) k (hi ▸ (inr_mem_outside i i false).mpr rfl)
  have hPrefix : (chainPrefixes r m).card = r - 1 := by
    rw [chainPrefixes,Finset.card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro k hk l hl h
      have hc := congrArg Finset.card h
      rw [prefix_card (Finset.mem_Icc.mp hk).2,prefix_card (Finset.mem_Icc.mp hl).2] at hc
      exact hc
  have hPair : ((Finset.univ : Finset (Fin m)).image (outsidePair r m)).card = m := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j h
      exact (inr_mem_outside i j false).mp (h ▸ (inr_mem_outside j j false).mpr rfl)
  rw [familySides,Finset.card_union_of_disjoint hD,hPrefix,hPair]
  omega

/-- Rooted caterpillar specialization of the incomplete-coverage family. -/
theorem large_patchy_family (r m : ℕ) (hr : 2 ≤ r) (hm : 2 ≤ m) :
    let P := (List.finRange m).map (chainSource r m)
    (∀ T ∈ P, T.Valid ∧ T.leaves.card = r + 2 ∧ T.leaves ≠ LeafUnion P) ∧
      (supertree P).leaves.card = r + 2 * m ∧
      (supertree P).cuts.card = 2 * (r + m - 1) := by
  change (∀ T ∈ patchProfile r m, T.Valid ∧ T.leaves.card = r + 2 ∧
    T.leaves ≠ LeafUnion (patchProfile r m)) ∧
    (supertree (patchProfile r m)).leaves.card = r + 2 * m ∧
    (supertree (patchProfile r m)).cuts.card = 2 * (r + m - 1)
  refine ⟨?_,?_,?_⟩
  · intro T hT
    obtain ⟨i,rfl⟩ := elem_profile hT
    exact ⟨chain_is_valid hr i,chain_card i,chain_missing hm i⟩
  · change (LeafUnion (patchProfile r m)).card = r + 2 * m
    rw [patch_union hm]
    simp [mul_comm]
  · have hComp : Injective
        (fun (A : Finset (PatchTaxon r m)) => LeafUnion (patchProfile r m) \ A) := by
      intro A B h
      have hA : A ⊆ LeafUnion (patchProfile r m) := by rw [patch_union hm]; exact Finset.subset_univ _
      have hB : B ⊆ LeafUnion (patchProfile r m) := by rw [patch_union hm]; exact Finset.subset_univ _
      have h' := congrArg (fun X => LeafUnion (patchProfile r m) \ X) h
      simpa only [Finset.sdiff_sdiff_eq_self hA,Finset.sdiff_sdiff_eq_self hB] using h'
    rw [family_cuts hr hm,Finset.card_union_of_disjoint (family_disjoint hr hm),
      Finset.card_image_of_injective _ hComp,family_card (m := m) hr]
    omega

end CoverageSplits
