module

public import LevelOneTriples.KWPaths

@[expose] public noncomputable section

namespace LevelOneTriples.KW.Frame
open Finset Witness N

variable (F : Frame)

lemma label_iff {O : Finset Taxon} {c : Taxon → Bool} (h : Arranged F.toOrderData O c)
    (x : Taxon) : Vertex.leaf x ∈ F.graph.vertices ↔ x ∈ kTaxa F.k O := by
  have hk := F.hk
  have core : ({Taxon.a,Taxon.b} ∪ O) ⊆ kTaxa F.k O := by
    intro y hy
    simp only [mem_union,mem_insert,mem_singleton] at hy
    simp only [kTaxa,mem_insert,mem_union,mem_image,mem_range]
    rcases hy with (rfl|rfl)|ho
    · exact .inr (.inr (.inl (.inl ⟨0,by omega,rfl⟩)))
    · exact .inr (.inr (.inl (.inr ⟨0,by omega,rfl⟩)))
    exact .inr (.inl ho)
  constructor
  · intro hx
    obtain ⟨u,hu,he⟩ := F.unpack hx
    cases u <;> simp [code,valid] at hu he
    · exact core ((h.exactSet x).mpr ⟨_,_,hu,he⟩)
    · simp [kTaxa,← he]
    · simp only [kTaxa,mem_insert,mem_union,mem_image,mem_range]
      exact .inr (.inr (.inr ⟨_,hu,he⟩))
    · rename_i b i
      simp only [kTaxa,mem_insert,mem_union,mem_image,mem_range]
      cases b
      · exact .inr (.inr (.inl (.inl ⟨i,hu.2,he⟩)))
      · exact .inr (.inr (.inl (.inr ⟨i,hu.2,he⟩)))
  have tipmem (y : Taxon) (hy : y ∈ ({Taxon.a,Taxon.b} ∪ O)) :
      Vertex.leaf y ∈ F.graph.vertices := by
    obtain ⟨b,i,hi,rfl⟩ := (h.exactSet y).mp hy
    exact F.code_mem (v := tip b i) hi
  have markmem (b : Bool) (i : ℕ) (hi : i < F.k) :
      Vertex.leaf (kMark b i) ∈ F.graph.vertices := by
    by_cases hn : i = 0
    · apply tipmem
      cases b <;> simp [hn,kMark]
    exact F.code_mem (v := mark b i) ⟨by omega,hi⟩
  simp only [kTaxa,mem_insert,mem_union,mem_image,mem_range]
  rintro (rfl|ho|((⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)|⟨i,hi,rfl⟩))
  · exact F.code_mem (v := sent) trivial
  · exact tipmem x (mem_union_right _ ho)
  · exact markmem false i hi
  · exact markmem true i hi
  · exact F.code_mem (v := bot i) hi

variable {F} (hs : F.Sound)
include hs

lemma indeg {v : N} (hv : F.valid v) : F.graph.indeg (F.code v) = indegree v := by
  rw [in_degree hs hv,in_count]

lemma outdeg {v : N} (hv : F.valid v) : F.graph.outdeg (F.code v) = outdegree v := by
  rw [out_degree hs hv,out_count _ hv]

omit hs in
lemma rooted {O : Finset Taxon} {c : Taxon → Bool} (h : Arranged F.toOrderData O c) :
    Rooted F.graph (kTaxa F.k O) := by
  have hs : F.Sound := ⟨O,c,h⟩
  refine ⟨F.code_mem (v := root) trivial, (indeg hs (v := root) trivial).trans ?_,?_,?_,
    F.label_iff h,?_,?_,?_⟩
  · rfl
  · intro a b ha
    obtain ⟨u,v,hu,e,rfl,rfl⟩ := F.unpackArc ha
    exact ⟨F.code_mem hu,F.code_mem (F.out_valid hu e),no_backtrack hs hu e⟩
  · intro a ha
    obtain ⟨u,hu,rfl⟩ := F.unpack ha
    exact F.from_root hu
  · intro x hx
    obtain ⟨u,hu,he⟩ := F.unpack ((F.label_iff h x).mpr hx)
    rw [← he,outdeg hs hu]
    cases u <;> simp [code,outdegree] at he ⊢
  · intro i hi
    obtain ⟨u,hu,he⟩ := F.unpack hi
    rw [← he,outdeg hs hu]
    cases u <;> simp [code,outdegree] at he ⊢
  · intro a ha
    obtain ⟨u,hu,rfl⟩ := F.unpack ha
    rw [indeg hs hu,outdeg hs hu]
    cases u <;> simp [indegree,outdegree]

omit hs in
lemma binary {O : Finset Taxon} {c : Taxon → Bool} (h : Arranged F.toOrderData O c) :
    Binary F.graph (kTaxa F.k O) := by
  have hs : F.Sound := ⟨O,c,h⟩
  refine ⟨⟨rooted h,?_⟩,?_⟩
  · intro u hr
    obtain ⟨x,hx,rfl⟩ := F.unpack hr.1
    have hd := hr.2
    rw [indeg hs hx] at hd
    rw [indeg hs hx,outdeg hs hx]
    cases x <;> simp [indegree,outdegree] at hd ⊢
  intro u hu
  obtain ⟨x,hx,rfl⟩ := F.unpack hu
  rw [indeg hs hx,outdeg hs hx]
  cases x <;> simp [indegree,outdegree]

lemma normal : Normal F.graph := by
  constructor
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := F.unpack hx
    rw [outdeg hs hu]
    intro ho
    suffices ∃ v, v ∈ F.out u ∧ indegree v = 1 by
      obtain ⟨v,hv,h₁⟩ := this
      exact ⟨F.code v,F.arcs hu hv,(indeg hs (F.out_valid hu hv)).trans h₁⟩
    cases u <;> simp only [out] <;> try exact (Nat.lt_irrefl 0 ho).elim
    · exact ⟨bridge,by simp [indegree]⟩
    · exact ⟨lane false (F.k-1),by simp [indegree]⟩
    · rename_i b i
      exact ⟨fork b i,by simp [indegree]⟩
    · rename_i b i
      exact ⟨if i = 0 then stem b 0 else mark b i,by split <;> simp_all [indegree]⟩
    · rename_i i
      exact ⟨bot i,by simp [indegree]⟩
    · rename_i b i
      exact ⟨tip b i,by simp [indegree]⟩
  · rintro x y h ⟨z,hz,ne,hr⟩
    obtain ⟨u,v,hu,he,rfl,rfl⟩ := F.unpackArc h
    obtain ⟨w,hw,rfl⟩ := from_code hs hu hz
    exact shortcuts hs hu he hw ne hr

lemma budget : KGlobal F.graph F.k := by
  let S := (range F.k).image fun i => F.code (hub i)
  have sub : S ⊆ F.graph.vertices := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact F.code_mem (v := hub i) (mem_range.mp hi)
  unfold KGlobal
  rw [← sum_subset sub (f := fun x => F.graph.indeg x - 1) (by
    intro x hx hn
    obtain ⟨v,hv,rfl⟩ := F.unpack hx
    rw [indeg hs hv]
    cases v <;> simp [indegree]
    rename_i i
    exact (hn (mem_image.mpr ⟨i,mem_range.mpr hv,rfl⟩)).elim)]
  calc
    _ ≤ ∑ _ ∈ S, (1 : ℕ) := by
      apply sum_le_sum
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      rw [indeg hs (v := hub i) (mem_range.mp hi)]
      simp [indegree]
    _ = S.card := by simp
    _ ≤ F.k := card_image_le.trans (card_range _).le

end LevelOneTriples.KW.Frame
