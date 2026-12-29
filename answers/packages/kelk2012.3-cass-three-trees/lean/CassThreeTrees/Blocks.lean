module

public import CassThreeTrees.Paths

@[expose] public section
namespace CassThreeTrees

section

open Finset

variable {G : Digraph} {S B : Finset Nat} {r z a v : Nat} {L : Taxon → Nat} {f : Nat → Nat}

namespace Cut

theorem parent_in (c : Cut G S r z B) (hf : Switching G S r f) (hv : v ∈ B) :
    (f v = z ∨ f v ∈ B) ∧ f v < v := by
  have hne : v ≠ r := by rintro rfl; exact c.protectedRoot hv
  obtain ⟨hm,hlt⟩ := hf.parent (c.sub hv) hne
  refine ⟨?_,hlt⟩
  by_contra h
  exact (c.separated v hv (f v) hm (fun t => h (.inr t)) (fun t => h (.inl t))).1
    (hf.choose v (c.sub hv) hne)

theorem through (c : Cut G S r z B) (hf : Switching G S r f) (ha : a ∉ B)
    (hv : v ∈ B) : Anc f a v ↔ Anc f a z := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    have hne : a ≠ v := by rintro rfl; exact ha hv
    refine Iff.trans ⟨fun h => Anc.prev h hne, fun h => Anc.trans h ⟨1,rfl⟩⟩ ?_
    obtain ⟨h,lt⟩ := c.parent_in hf hv
    rcases h with eq|hm
    · rw [eq]
    · exact ih _ lt hm

theorem below (c : Cut G S r z B) (hf : Switching G S r f) (hv : v ∈ B) :
    z < v := by
  have h : z ≠ v := by rintro rfl; exact c.out hv
  exact lt_of_le_of_ne (((c.through hf c.out hv).mpr (Anc.self _ _)).le hf) h

theorem parent_out (c : Cut G S r z B) (hf : Switching G S r f) (hv : v ∈ S)
    (hout : v ∉ B) (hne : v ≠ r) : f v ∉ B := by
  intro h
  have hvz : v ≠ z := (lt_trans (c.below hf h) (hf.parent hv hne).2).ne'
  exact (c.separated (f v) h v hv hout hvz).2 (hf.choose v hv hne)

theorem descends (c : Cut G S r z B) (hs : Represents G S r L) (hf : Switching G S r f)
    (ha : a ∈ B) (hv : v ∈ S) (anc : Anc f a v) : v ∈ B := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases e : a = v
    · exact e ▸ ha
    have hne : v ≠ r := ((hs.least a (c.sub ha)).trans_lt (lt_of_le_of_ne (anc.le hf) e)).ne'
    obtain ⟨hm,lt⟩ := hf.parent hv hne
    by_contra hout
    exact c.parent_out hf hv hout hne (ih _ lt hm (anc.prev e))

theorem side_size (c : Cut G S r z B) (hs : Represents G S r L) :
    TrivialSide (fun i => L i ∈ B) := by
  apply small_side
  intro m hm
  obtain ⟨w,u,hw,_,h⟩ := hs.showCluster m hm
  by_cases hu : u ∈ B
  · exact .inr (.inr fun i hi => c.descends hs hw hu (hs.labels i) ((h i).mp hi))
  by_cases hz : Anc w u z
  · exact .inr (.inl fun i hi => (h i).mpr ((c.through hw hu hi).mpr hz))
  exact .inl fun i hi hi' => hz ((c.through hw hu hi).mp ((h i).mp hi'))

theorem left (c : Cut G S r z B) (hs : Represents G S r L)
    (x : Taxon) (hx : ∀ i, L i ∈ B → i = x) :
    Represents G (S \ B) r (fun i => if L i ∈ B then z else L i) := by
  refine ⟨mem_sdiff.mpr ⟨hs.root,c.protectedRoot⟩,
    fun v hv => hs.least v (mem_sdiff.mp hv).1, ?_, ?_⟩
  · intro i
    by_cases h : L i ∈ B
    · rw [ite_eq_left h]
      exact mem_sdiff.mpr ⟨c.hinge,c.out⟩
    · rw [ite_eq_right h]
      exact mem_sdiff.mpr ⟨hs.labels i,h⟩
  · intro m hm
    obtain ⟨w,u,hw,hu,h⟩ := hs.showCluster m hm
    have hout : u ∉ B := by
      intro hin
      obtain ⟨i,j,ne,hi,hj⟩ := (proper_inputs m hm).2.1
      have hx' (i : Taxon) (hi : holds m i) : i = x :=
        hx i (c.descends hs hw hin (hs.labels i) ((h i).mp hi))
      exact ne ((hx' i hi).trans (hx' j hj).symm)
    refine ⟨w,u,⟨hw.down,?_⟩,mem_sdiff.mpr ⟨hu,hout⟩,?_⟩
    · intro v hv ne
      obtain ⟨hv',hv''⟩ := mem_sdiff.mp hv
      obtain ⟨ha,hb,lt⟩ := mem_filter.mp (hw.choose v hv' ne)
      exact mem_filter.mpr ⟨ha,mem_sdiff.mpr ⟨hb,c.parent_out hw hv' hv'' ne⟩,lt⟩
    · intro i
      rw [h]
      split
      · exact c.through hw hout (by assumption)
      · rfl

theorem right (c : Cut G S r z B) (hs : Represents G S r L) (hx : ∀ i, L i ∈ B) :
    Represents G (insert z B) z L := by
  obtain ⟨f,hf⟩ := hs.switch
  refine ⟨mem_insert_self _ _, ?_, fun i => mem_insert_of_mem (hx i), ?_⟩
  · intro v hv
    rcases mem_insert.mp hv with e|h
    · exact e.ge
    · exact (c.below hf h).le
  · intro m hm
    obtain ⟨w,u,hw,_,h⟩ := hs.showCluster m hm
    have hin : u ∈ B := by
      by_contra hout
      obtain ⟨i,_,_,hi,_⟩ := (proper_inputs m hm).2.1
      obtain ⟨j,hj⟩ := (proper_inputs m hm).2.2
      exact hj ((h j).mpr ((c.through hw hout (hx j)).mpr
        ((c.through hw hout (hx i)).mp ((h i).mp hi))))
    refine ⟨w,u,⟨hw.down,?_⟩,mem_insert_of_mem hin,h⟩
    · intro v hv ne
      have hv' := (mem_insert.mp hv).resolve_left ne
      have ne' : v ≠ r := by rintro rfl; exact c.protectedRoot hv'
      obtain ⟨ha,_,lt⟩ := mem_filter.mp (hw.choose v (c.sub hv') ne')
      exact mem_filter.mpr ⟨ha,mem_insert.mpr (c.parent_in hw hv').1,lt⟩

end Cut

theorem representing_block (hs : Represents G S r L) :
    ∃ T ⊆ S, ∃ a M, Represents G T a M ∧ Block G T a := by
  induction S using Finset.strongInductionOn generalizing r L with
  | _ S ih =>
    by_cases he : Block G S r
    · exact ⟨S,Subset.rfl,r,L,hs,he⟩
    obtain ⟨z,B,c⟩ := not_not.mp he
    rcases c.side_size hs with ⟨x,hx⟩|hx
    · have sub : S \ B ⊂ S := by
        obtain ⟨v,hv⟩ := c.side
        exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (c.sub hv))).2 hv⟩
      obtain ⟨T,ht,result⟩ := ih _ sub (c.left hs x hx)
      exact ⟨T,ht.trans sub.1,result⟩
    · have sub : insert z B ⊂ S := by
        obtain ⟨v,hv,hb,hne⟩ := c.other
        exact ⟨insert_subset c.hinge c.sub,fun h => hb ((mem_insert.mp (h hv)).resolve_left hne)⟩
      obtain ⟨T,ht,result⟩ := ih _ sub (c.right hs hx)
      exact ⟨T,ht.trans sub.1,result⟩

end

end CassThreeTrees
