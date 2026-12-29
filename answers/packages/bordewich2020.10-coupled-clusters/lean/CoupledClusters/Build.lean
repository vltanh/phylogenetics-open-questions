module

public import CoupledClusters.Common

set_option autoImplicit false

@[expose] public section

namespace CoupledClustersChallenge
open CoupledClusters
noncomputable section
open Finset
open scoped Classical

variable {P : Profile} {K : Template} {t : Row} {C D : Finset ℕ}
variable {i j k c d x : ℕ} {a b z : V} {U S B : Finset V} {F G : Family}

lemma triple_swap (h : LocalTriple P K c a b z) : LocalTriple P K c b a z := by
  obtain ⟨hab,hbz,haz,t,ht,C,hc,reg,test,va,vb,vz,sa,sb,sz⟩ := h
  exact ⟨hab.symm,haz,hbz,t,ht,C,hc,reg,test,vb,va,vz,sb,sa,sz⟩

lemma nested_compatible (nest : Nested F) (covers : ∀ a b z, LocalTriple P K c a b z →
    Realizes F a b z) : CompatibleComponent P K c := by
  intro U _ hU
  let valid := F.filter fun E => (U ∩ E).Nonempty ∧ U ∩ E ≠ U
  rcases valid.eq_empty_or_nonempty with empty | pos
  · obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp hU
    refine ⟨{u},singleton_subset_iff.mpr hu,singleton_nonempty _,?_,?_⟩
    · exact fun eq => ne (mem_singleton.mp (eq.symm ▸ hv)).symm
    intro a ha b _ _ z hz h
    obtain ⟨E,he,ae,_,ze⟩ := covers _ _ _ h
    have mem : E ∈ valid := mem_filter.mpr ⟨he,
      ⟨a, mem_inter.mpr ⟨singleton_subset_iff.mpr hu ha,ae⟩⟩,
      fun eq => ze (mem_inter.mp (eq.symm ▸ hz)).2⟩
    exact notMem_empty _ (empty ▸ mem)
  obtain ⟨E,he,largest⟩ := exists_max_image valid (fun D => (U ∩ D).card) pos
  obtain ⟨ef,ne,miss⟩ := mem_filter.mp he
  refine ⟨_,inter_subset_left,ne,miss,?_⟩
  intro a ha b hb nb z hz h
  obtain ⟨G,hg,ag,bg,zg⟩ := covers _ _ _ h
  have val : G ∈ valid := mem_filter.mpr ⟨hg,⟨a,mem_inter.mpr ⟨(mem_inter.mp ha).1,ag⟩⟩,
    fun eq => zg (mem_inter.mp (eq.symm ▸ hz)).2⟩
  rcases nest E ef G hg with dis|le|le
  · exact disjoint_left.mp dis (mem_inter.mp ha).2 ag
  · exact (not_lt_of_ge (largest G val)) (card_lt_card
      ⟨inter_subset_inter Subset.rfl le,fun sub => nb (sub (mem_inter.mpr ⟨hb,bg⟩))⟩)
  exact nb (mem_inter.mpr ⟨hb,le bg⟩)

lemma join_forked (hf : Forked U F) (hg : Forked B G) (dis : Disjoint U B) :
    Forked (U ∪ B) (insert (U ∪ B) (F ∪ G)) := by
  have parts : ∀ D ∈ insert (U ∪ B) (F ∪ G), D.Nonempty ∧ D ⊆ U ∪ B := by
    intro D h
    rcases mem_insert.mp h with rfl|h
    · exact ⟨(hf.parts _ hf.root).1.mono subset_union_left,Subset.rfl⟩
    rcases mem_union.mp h with h|h
    · exact ⟨(hf.parts _ h).1,(hf.parts _ h).2.trans subset_union_left⟩
    exact ⟨(hg.parts _ h).1,(hg.parts _ h).2.trans subset_union_right⟩
  refine ⟨mem_insert_self _ _,parts,?_,?_,?_⟩
  · intro u hu
    exact mem_insert_of_mem (mem_union.mpr ((mem_union.mp hu).imp (hf.tips u) (hg.tips u)))
  · intro D hd E he
    rcases mem_insert.mp hd with rfl|d
    · exact Or.inr (Or.inr (parts _ he).2)
    rcases mem_insert.mp he with rfl|e
    · exact Or.inr (Or.inl (parts _ hd).2)
    rcases mem_union.mp d with d|d <;> rcases mem_union.mp e with e|e
    · exact hf.nested _ d _ e
    · exact Or.inl (dis.mono (hf.parts _ d).2 (hg.parts _ e).2)
    · exact Or.inl (dis.symm.mono (hg.parts _ d).2 (hf.parts _ e).2)
    exact hg.nested _ d _ e
  · intro D hd size
    rcases mem_insert.mp hd with rfl|h
    · exact ⟨U,mem_insert_of_mem (mem_union_left _ hf.root),B,
        mem_insert_of_mem (mem_union_right _ hg.root),dis,rfl⟩
    rcases mem_union.mp h with d|d
    · obtain ⟨A,a,C,b,x,y⟩ := hf.split _ d size
      exact ⟨A,mem_insert_of_mem (mem_union_left _ a),C,mem_insert_of_mem (mem_union_left _ b),x,y⟩
    obtain ⟨A,a,C,b,x,y⟩ := hg.split _ d size
    exact ⟨A,mem_insert_of_mem (mem_union_right _ a),C,mem_insert_of_mem (mem_union_right _ b),x,y⟩

lemma single_forked (a : V) : Forked {a} {{a}} := by
  refine ⟨mem_singleton_self _, ?_, ?_, ?_, ?_⟩
  · intro D hd
    rw [mem_singleton.mp hd]
    exact ⟨singleton_nonempty _,Subset.rfl⟩
  · simp
  · intro D hd E he
    rw [mem_singleton.mp hd,mem_singleton.mp he]
    exact Or.inr (Or.inl Subset.rfl)
  · simp

lemma recursive_build (ok : CompatibleComponent P K c) (ne : S.Nonempty)
    (sub : S ⊆ symbols P K c) :
    ∃ F, Forked S F ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ z ∈ S,
      LocalTriple P K c a b z → Realizes F a b z := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases small : S.card ≤ 1
    · obtain ⟨a,rfl⟩ := card_eq_one.mp (Nat.le_antisymm small (card_pos.mpr ne))
      refine ⟨_,single_forked a,?_⟩
      intro u hu v hv z _ h
      exact (h.1 ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)).elim
    obtain ⟨U,subU,pos,miss,cross⟩ := ok S sub (by omega)
    let B := S \ U
    have dis : Disjoint U B := disjoint_sdiff_self_right
    have un : U ∪ B = S := union_sdiff_of_subset subU
    have big : B.Nonempty := sdiff_nonempty.mpr (fun h => miss (Subset.antisymm subU h))
    have lt : B ⊂ S := by
      obtain ⟨a,ha⟩ := pos
      exact ⟨sdiff_subset,fun h => disjoint_left.mp dis ha (h (subU ha))⟩
    obtain ⟨F,f,x⟩ := ih U (Finset.ssubset_iff_subset_ne.mpr ⟨subU,miss⟩) pos (subU.trans sub)
    obtain ⟨G,g,y⟩ := ih B lt big (lt.1.trans sub)
    refine ⟨_,un ▸ join_forked f g dis,?_⟩
    intro a ha b hb z hz h
    by_cases m : a ∈ U
    · have mb := by_contra fun nb => cross a m b hb nb z hz h
      by_cases mz : z ∈ U
      · obtain ⟨D,hD,k⟩ := x a m b mb z mz h
        exact ⟨D,mem_insert_of_mem (mem_union_left _ hD),k⟩
      exact ⟨U,mem_insert_of_mem (mem_union_left _ f.root),m,mb,mz⟩
    have n : b ∉ U := fun mb => cross b mb a ha m z hz (triple_swap h)
    have ma : a ∈ B := mem_sdiff.mpr ⟨ha,m⟩
    have mb : b ∈ B := mem_sdiff.mpr ⟨hb,n⟩
    by_cases mz : z ∈ B
    · obtain ⟨D,hD,k⟩ := y a ma b mb z mz h
      exact ⟨D,mem_insert_of_mem (mem_union_right _ hD),k⟩
    exact ⟨B,mem_insert_of_mem (mem_union_right _ g.root),ma,mb,mz⟩

end
end CoupledClustersChallenge
