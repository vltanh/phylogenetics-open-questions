module

public import CoverageSplits.Validity

@[expose] public section

namespace CoverageSplits

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] in
private theorem source_eq {T U : Source α} (hl : T.leaves = U.leaves) (hc : T.cuts = U.cuts) :
    T = U := by
  cases T
  cases U
  simp_all

theorem source_order_invariant {P Q : List (Source α)} (h : P.Perm Q) :
    supertree P = supertree Q := by
  have hMem (T : Source α) : T ∈ P ↔ T ∈ Q := h.mem_iff
  have hLeaf : LeafUnion P = LeafUnion Q := by
    ext x
    simp only [mem_leafUnion, hMem]
  have hCohort (c : α) : Cohort P c = Cohort Q c := by
    ext x
    simp only [mem_cohort, hMem, hLeaf]
  apply source_eq hLeaf
  ext A
  simp only [mem_supertree, Selected, Witnessed, CompleteCoverage, ClassSide, hMem, hLeaf, hCohort]

omit [DecidableEq α] [DecidableEq β] in
private theorem mem_map_equiv (e : α ≃ β) (x : α) (A : Finset α) :
    e x ∈ A.map e.toEmbedding ↔ x ∈ A := by simp

omit [DecidableEq α] in
private theorem cuts_map_iff (e : α ≃ β) (T : Source α) (A : Finset α) :
    A.map e.toEmbedding ∈ (T.rename e).cuts ↔ A ∈ T.cuts := by
  constructor
  · intro h
    obtain ⟨B,hB,he⟩ := Finset.mem_image.mp h
    exact (Finset.map_injective e.toEmbedding he) ▸ hB
  · exact Finset.mem_image_of_mem _

private theorem exists_mem_map {γ δ : Type*} (f : γ → δ) (P : List γ) (p : δ → Prop) :
    (∃ b ∈ P.map f, p b) ↔ ∃ a ∈ P, p (f a) := by
  constructor
  · rintro ⟨b,hb,hp⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact ⟨a,ha,hp⟩
  · rintro ⟨a,ha,hp⟩
    exact ⟨f a,List.mem_map_of_mem ha,hp⟩

private theorem rename_union (e : α ≃ β) (P : List (Source α)) :
    LeafUnion (P.map (Source.rename e)) = (LeafUnion P).map e.toEmbedding := by
  ext x
  obtain ⟨x,rfl⟩ := e.surjective x
  rw [mem_map_equiv, mem_leafUnion, mem_leafUnion, exists_mem_map]
  simp only [Source.rename, mem_map_equiv]

private theorem rename_cohort (e : α ≃ β) (P : List (Source α)) (c : α) :
    Cohort (P.map (Source.rename e)) (e c) = (Cohort P c).map e.toEmbedding := by
  ext x
  obtain ⟨x,rfl⟩ := e.surjective x
  rw [mem_map_equiv, mem_cohort, mem_cohort, rename_union, mem_map_equiv,List.forall_mem_map]
  simp only [Source.rename, mem_map_equiv]

private theorem rename_nontrivial (e : α ≃ β) (X A : Finset α) :
    Nontrivial (X.map e.toEmbedding) (A.map e.toEmbedding) ↔ Nontrivial X A := by
  simp [Nontrivial, ← Finset.map_sdiff]

private theorem rename_informative (e : α ≃ β) (T : Source α) (A : Finset α) :
    Informative (T.rename e) (A.map e.toEmbedding) ↔ Informative T A := by
  simp [Informative, Source.rename, ← Finset.map_inter, ← Finset.map_sdiff]

private theorem rename_witnessed (e : α ≃ β) (P : List (Source α)) (A : Finset α) :
    Witnessed (P.map (Source.rename e)) (A.map e.toEmbedding) ↔ Witnessed P A := by
  unfold Witnessed
  rw [exists_mem_map, List.forall_mem_map]
  simp only [rename_informative]
  refine and_congr_right fun _ => forall₂_congr (fun T _ => ?_)
  rw [show (T.rename e).leaves = T.leaves.map e.toEmbedding from rfl,
    ← Finset.map_inter, cuts_map_iff]

private theorem rename_complete (e : α ≃ β) (P : List (Source α)) :
    CompleteCoverage (P.map (Source.rename e)) ↔ CompleteCoverage P := by
  simp only [CompleteCoverage, rename_union, List.forall_mem_map, Source.rename,
    (Finset.map_injective e.toEmbedding).eq_iff]

private theorem rename_class (e : α ≃ β) (P : List (Source α)) (A : Finset α) :
    ClassSide (P.map (Source.rename e)) (A.map e.toEmbedding) ↔ ClassSide P A := by
  constructor
  · rintro ⟨c,hc,hA,T',hT',hProper⟩
    obtain ⟨c,rfl⟩ := e.surjective c
    obtain ⟨T,hT,rfl⟩ := List.mem_map.mp hT'
    rw [rename_union, mem_map_equiv] at hc
    rw [rename_cohort, Finset.map_subset_map] at hA
    rw [rename_cohort, show (T.rename e).leaves = T.leaves.map e.toEmbedding from rfl,
      Finset.map_ssubset_map] at hProper
    exact ⟨c,hc,hA,T,hT,hProper⟩
  · rintro ⟨c,hc,hA,T,hT,hProper⟩
    refine ⟨e c,?_,?_,T.rename e,List.mem_map_of_mem hT,?_⟩
    · rwa [rename_union,mem_map_equiv]
    · rwa [rename_cohort,Finset.map_subset_map]
    · rwa [rename_cohort, show (T.rename e).leaves = T.leaves.map e.toEmbedding from rfl,
        Finset.map_ssubset_map]

private theorem rename_selected (e : α ≃ β) (P : List (Source α)) (A : Finset α) :
    Selected (P.map (Source.rename e)) (A.map e.toEmbedding) ↔ Selected P A := by
  simp only [Selected, rename_union, rename_nontrivial, rename_witnessed, rename_complete,
    ← Finset.map_sdiff, rename_class]

theorem taxon_equivariant (e : α ≃ β) (P : List (Source α)) :
    supertree (P.map (Source.rename e)) = (supertree P).rename e := by
  apply source_eq (rename_union e P)
  ext B
  have hB : (B.map e.symm.toEmbedding).map e.toEmbedding = B := by
    ext x
    rw [Finset.mem_map_equiv,Finset.mem_map_equiv,Equiv.symm_symm,Equiv.apply_symm_apply]
  rw [← hB]
  rw [cuts_map_iff, mem_supertree, mem_supertree, rename_selected]

end CoverageSplits
