module

public import CoverageSplits.Defs

@[expose] public section

namespace CoverageSplits

variable {α : Type*} [DecidableEq α]

private theorem mem_accumulated (x : α) (P : List (Source α)) (S : Finset α) :
    x ∈ P.foldl (fun available T => available ∪ T.leaves) S ↔
      x ∈ S ∨ ∃ T ∈ P, x ∈ T.leaves := by
  induction P generalizing S with
  | nil => simp
  | cons T P ih =>
    simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons]
    grind

theorem mem_leafUnion {x : α} {P : List (Source α)} :
    x ∈ LeafUnion P ↔ ∃ T ∈ P, x ∈ T.leaves := by
  simp [LeafUnion, mem_accumulated]

theorem leaves_subset {T : Source α} {P : List (Source α)} (hT : T ∈ P) :
    T.leaves ⊆ LeafUnion P :=
  fun _ hx => mem_leafUnion.mpr ⟨T, hT, hx⟩

theorem mem_cohort {P : List (Source α)} {x c : α} :
    x ∈ Cohort P c ↔ x ∈ LeafUnion P ∧ ∀ T ∈ P, x ∈ T.leaves ↔ c ∈ T.leaves := by
  classical
  simp [Cohort]

private theorem disjoint_compl_left {X A B : Finset α} (hB : B ⊆ X) :
    Disjoint (X \ A) B ↔ B ⊆ A := by
  constructor
  · intro h x hx
    by_contra hh
    exact Finset.disjoint_left.mp h (Finset.mem_sdiff.mpr ⟨hB hx, hh⟩) hx
  · intro h
    exact Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_sdiff.mp hx).2 (h hy)

private theorem subset_compl {X A B : Finset α} (hB : B ⊆ X) :
    B ⊆ X \ A ↔ Disjoint A B := by
  constructor
  · intro h
    exact Finset.disjoint_left.mpr fun x ha hb => (Finset.mem_sdiff.mp (h hb)).2 ha
  · intro h x hx
    exact Finset.mem_sdiff.mpr ⟨hB hx, fun ha => Finset.disjoint_left.mp h ha hx⟩

private theorem compatible_comm (X A B : Finset α) :
    Compatible X A B ↔ Compatible X B A := by
  simp only [Compatible]
  rw [show Disjoint A B ↔ Disjoint B A from disjoint_comm,
    show Disjoint (X \ A) (X \ B) ↔ Disjoint (X \ B) (X \ A) from disjoint_comm]
  tauto

theorem compatible_compl_left {X A B : Finset α} (hA : A ⊆ X) (hB : B ⊆ X) :
    Compatible X (X \ A) B ↔ Compatible X A B := by
  unfold Compatible
  rw [disjoint_compl_left hB, subset_compl hB]
  rw [Finset.sdiff_sdiff_eq_self hA,
    show Disjoint A (X \ B) ↔ A ⊆ B from disjoint_comm.trans (disjoint_compl_left hA)]
  have h : X \ A ⊆ B ↔ Disjoint (X \ A) (X \ B) := by
    rw [disjoint_comm, disjoint_compl_left Finset.sdiff_subset]
  rw [h]
  tauto

theorem compatible_compl_right {X A B : Finset α} (hA : A ⊆ X) (hB : B ⊆ X) :
    Compatible X A (X \ B) ↔ Compatible X A B := by
  rw [compatible_comm, compatible_compl_left hB hA, compatible_comm]

private theorem inter_compl {X A L : Finset α} (hL : L ⊆ X) :
    (X \ A) ∩ L = L \ A := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_sdiff]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hL h.1,h.2⟩,h.1⟩⟩

private theorem sdiff_inter_eq {X A L : Finset α} (hL : L ⊆ X) :
    L \ (X \ A) = A ∩ L := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_sdiff]
  constructor
  · intro h
    exact ⟨by_contra fun q => h.2 ⟨hL h.1,q⟩,h.1⟩
  · rintro ⟨ha,hl⟩
    exact ⟨hl,fun hx => hx.2 ha⟩

private theorem restricted_compl {L A : Finset α} :
    L \ (A ∩ L) = L \ A := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_inter]
  tauto

theorem informative_compl {P : List (Source α)} {T : Source α} (hT : T ∈ P) (A : Finset α) :
    Informative T (LeafUnion P \ A) ↔ Informative T A := by
  unfold Informative
  rw [inter_compl (leaves_subset hT),sdiff_inter_eq (leaves_subset hT),and_comm]

private theorem witnessed_compl {P : List (Source α)} {A : Finset α}
    (hvalid : ∀ T ∈ P, T.Valid) (h : Witnessed P A) : Witnessed P (LeafUnion P \ A) := by
  refine ⟨h.1.imp fun T ⟨hT, hI⟩ => ⟨hT, (informative_compl hT A).mpr hI⟩, ?_⟩
  intro T hT hI
  have hMem := h.2 T hT ((informative_compl hT A).mp hI)
  have hCut := ((hvalid T hT).2.1 _ hMem).2
  rwa [inter_compl (leaves_subset hT), ← restricted_compl]

theorem selected_compl {P : List (Source α)} {A : Finset α}
    (hvalid : ∀ T ∈ P, T.Valid) (h : Selected P A) : Selected P (LeafUnion P \ A) := by
  have hNon : Nontrivial (LeafUnion P) ((LeafUnion P) \ A) := by
    rw [Nontrivial, Finset.sdiff_sdiff_eq_self h.1.1]
    exact ⟨Finset.sdiff_subset, h.1.2.2,h.1.2.1⟩
  refine ⟨hNon, witnessed_compl hvalid h.2.1, ?_⟩
  rw [Finset.sdiff_sdiff_eq_self h.1.1]
  have hChoice := h.2.2
  tauto

theorem mem_supertree {P : List (Source α)} {A : Finset α} :
    A ∈ (supertree P).cuts ↔ Selected P A := by
  classical
  simp only [supertree, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.right,fun h => ⟨h.1.1,h⟩⟩

private theorem cohort_eq_of_common {P : List (Source α)} {c b x : α}
    (hc : x ∈ Cohort P c) (hb : x ∈ Cohort P b) :
    Cohort P c = Cohort P b := by
  ext y
  simp only [mem_cohort] at *
  have hElem (T : Source α) (hT : T ∈ P) : c ∈ T.leaves ↔ b ∈ T.leaves :=
    (hc.2 T hT).symm.trans (hb.2 T hT)
  exact and_congr_right (fun _ => forall₂_congr (fun T hT => by rw [hElem T hT]))

private theorem whole_cohort_of_small_restriction {C L A : Finset α} {z : α}
    (hAC : A ⊆ C) (hCL : C ⊆ L) (hzL : z ∈ L) (hzC : z ∉ C)
    (hSmall : ¬ 2 ≤ (L \ A).card) : C ⊆ A := by
  intro x hx
  by_contra hxa
  have hPair : ({x,z} : Finset α) ⊆ L \ A := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_sdiff.mpr ⟨hCL hx,hxa⟩
    · exact Finset.mem_sdiff.mpr ⟨hzL, fun hz => hzC (hAC hz)⟩
  have hxz : x ≠ z := fun he => hzC (he ▸ hx)
  exact hSmall (by simpa [hxz] using Finset.card_le_card hPair)

private theorem compatible_class_sides {P : List (Source α)} {A B : Finset α}
    (hVA : Witnessed P A) (hVB : Witnessed P B)
    (hNA : Nontrivial (LeafUnion P) A) (hNB : Nontrivial (LeafUnion P) B)
    (hCA : ClassSide P A) (hCB : ClassSide P B)
    (hvalid : ∀ T ∈ P, T.Valid) : Compatible (LeafUnion P) A B := by
  by_cases hd : Disjoint A B
  · exact Or.inl hd
  obtain ⟨x,hxa,hxb⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨c,_,hA,T,hT,hRef⟩ := hCA
  obtain ⟨b,_,hB,_,_,_⟩ := hCB
  have hSame := cohort_eq_of_common (hA hxa) (hB hxb)
  rw [← hSame] at hB
  obtain ⟨z,hzL,hzC⟩ := Finset.exists_of_ssubset hRef
  have hAL : A ⊆ T.leaves := hA.trans hRef.le
  have hBL : B ⊆ T.leaves := hB.trans hRef.le
  by_cases ha : 2 ≤ (T.leaves \ A).card
  · by_cases hb : 2 ≤ (T.leaves \ B).card
    · have hAcut : A ∈ T.cuts := by
        simpa [Finset.inter_eq_left.mpr hAL] using
          hVA.2 T hT ⟨by simpa [Finset.inter_eq_left.mpr hAL] using hNA.2.1,ha⟩
      have hBcut : B ∈ T.cuts := by
        simpa [Finset.inter_eq_left.mpr hBL] using
          hVB.2 T hT ⟨by simpa [Finset.inter_eq_left.mpr hBL] using hNB.2.1,hb⟩
      rcases (hvalid T hT).2.2 A hAcut B hBcut with hd' | hab | hba | hc
      · exact Or.inl hd'
      · exact Or.inr (Or.inl hab)
      · exact Or.inr (Or.inr (Or.inl hba))
      · exact False.elim (Finset.disjoint_left.mp hc
          (Finset.mem_sdiff.mpr ⟨hzL,fun hz => hzC (hA hz)⟩)
          (Finset.mem_sdiff.mpr ⟨hzL,fun hz => hzC (hB hz)⟩))
    · exact Or.inr (Or.inl (hA.trans (whole_cohort_of_small_restriction hB hRef.le hzL hzC hb)))
  · exact Or.inr (Or.inr (Or.inl
      (hB.trans (whole_cohort_of_small_restriction hA hRef.le hzL hzC ha))))

private theorem oriented_choice {P : List (Source α)} {A : Finset α}
    (hvalid : ∀ T ∈ P, T.Valid) (hNo : ¬ CompleteCoverage P) (hA : Selected P A) :
    ∃ B, (B = A ∨ B = LeafUnion P \ A) ∧ Selected P B ∧ ClassSide P B := by
  rcases hA.2.2 with hall | hclass | hclass
  · exact False.elim (hNo hall)
  · exact ⟨A,Or.inl rfl,hA,hclass⟩
  · exact ⟨_,Or.inr rfl,selected_compl hvalid hA,hclass⟩

private theorem selected_compatible {P : List (Source α)}
    (hvalid : ∀ T ∈ P, T.Valid) {A B : Finset α} (hA : Selected P A) (hB : Selected P B) :
    Compatible (LeafUnion P) A B := by
  by_cases hComplete : CompleteCoverage P
  · obtain ⟨T,hT,hI⟩ := hA.2.1.1
    have hLeaf := hComplete T hT
    have hLeft : A ∩ T.leaves = A := Finset.inter_eq_left.mpr (hLeaf ▸ hA.1.1)
    have hRight : B ∩ T.leaves = B := Finset.inter_eq_left.mpr (hLeaf ▸ hB.1.1)
    have hIB : Informative T B := by
      unfold Informative
      rw [hRight,hLeaf]
      exact hB.1.2
    have hACut := hA.2.1.2 T hT hI
    have hBCut := hB.2.1.2 T hT hIB
    rw [hLeft] at hACut
    rw [hRight] at hBCut
    rw [← hLeaf]
    exact (hvalid T hT).2.2 A hACut B hBCut
  · obtain ⟨A',hAeq,hA',hC⟩ := oriented_choice hvalid hComplete hA
    obtain ⟨B',hBeq,hB',hD⟩ := oriented_choice hvalid hComplete hB
    have h := compatible_class_sides hA'.2.1 hB'.2.1 hA'.1 hB'.1 hC hD hvalid
    have hAcomp : Compatible (LeafUnion P) A B' := by
      rcases hAeq with rfl | rfl
      · exact h
      · exact (compatible_compl_left hA.1.1 hB'.1.1).mp h
    rcases hBeq with rfl | rfl
    · exact hAcomp
    · exact (compatible_compl_right hA.1.1 hB.1.1).mp hAcomp

/-- The selected witnessed cuts form a valid split representation on the leaf union. -/
theorem supertree_valid (P : List (Source α)) (hne : P ≠ [])
    (hvalid : ∀ T ∈ P, T.Valid) :
    (supertree P).Valid ∧ (supertree P).leaves = LeafUnion P ∧
      ∀ A, A ∈ (supertree P).cuts ↔ Selected P A := by
  refine ⟨⟨?_,?_,?_⟩,rfl,fun _ => mem_supertree⟩
  · obtain ⟨T,hT⟩ := List.exists_mem_of_ne_nil P hne
    obtain ⟨a,ha⟩ := (hvalid T hT).1
    exact ⟨a,leaves_subset hT ha⟩
  · intro A hA
    let selected := mem_supertree.mp hA
    exact ⟨selected.1,mem_supertree.mpr (selected_compl hvalid selected)⟩
  · intro A hA B hB
    exact selected_compatible hvalid (mem_supertree.mp hA) (mem_supertree.mp hB)

theorem strict_consensus_on_common_leaves (P : List (Source α)) (hne : P ≠ [])
    (hvalid : ∀ T ∈ P, T.Valid) (hcover : CompleteCoverage P) (A : Finset α) :
    A ∈ (supertree P).cuts ↔ ∀ T ∈ P, A ∈ T.cuts := by
  rw [mem_supertree]
  constructor
  · intro hs T hT
    have hSub : A ⊆ T.leaves := by rw [hcover T hT]; exact hs.1.1
    have hI : Informative T A := by
      unfold Informative
      rw [Finset.inter_eq_left.mpr hSub, hcover T hT]
      exact hs.1.2
    simpa [Finset.inter_eq_left.mpr hSub] using hs.2.1.2 T hT hI
  · intro hCut
    obtain ⟨T,hT⟩ := List.exists_mem_of_ne_nil P hne
    have hNon := ((hvalid T hT).2.1 A (hCut T hT)).1
    rw [hcover T hT] at hNon
    have hI : Informative T A := by
      unfold Informative
      rw [hcover T hT, Finset.inter_eq_left.mpr hNon.1]
      exact hNon.2
    refine ⟨hNon,⟨⟨T,hT,hI⟩,?_⟩,Or.inl hcover⟩
    intro U hU _
    have hSub : A ⊆ U.leaves := by rw [hcover U hU]; exact hNon.1
    simpa [Finset.inter_eq_left.mpr hSub] using hCut U hU

end CoverageSplits
