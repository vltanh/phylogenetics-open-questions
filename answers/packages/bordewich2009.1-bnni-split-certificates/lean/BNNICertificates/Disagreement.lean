module
public import BNNICertificates.Localize
@[expose] public noncomputable section
namespace BNNICertificates
open scoped Classical
open Finset

variable {C a b s t : Side} {F G H : Topology} {i j n : ℕ}

theorem disagreement (n d : ℕ) (T W : Topology) (hT : binary n T) (hW : binary n W)
    (hne : W ≠ T) (hw : widthAtMost d n T W) :
    ∃ k ≤ d, ∃ P : Ports n k, P.Refines W ∧ P.Refines T ∧
      P.view W ≠ P.view T ∧ Disjoint (P.view W) (P.view T) := by
  have no : ¬ T ⊆ W := fun e => hne (eq_of_subset_of_card_le e (hW.2.1.trans hT.2.1.symm).le).symm
  obtain ⟨u,ht,hu⟩ := Finset.not_subset.mp no
  have ut : Admits n u := hT.2.2.1 _ ht
  let C := clusters n T W
  have tr : Hierarchy n C := consensus hT hW
  have outside : u ∉ C := by
    intro m
    rcases mem_insert.mp m with eq|m
    · have le := ut.2.2.2
      rw [eq,card_erase_of_mem hT.anchor,«universe»,card_range] at le
      have := hT.1
      omega
    rcases mem_union.mp m with e|e
    · exact hu (mem_inter.mp e).2
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    have := ut.2.2.1
    simp at this
  obtain ⟨s,hs,sub,low⟩ := tr.parent ut.lies
  have sn := (tr.inside _ hs).trans (erase_subset _ _)
  have small : u ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun e => outside (e.symm ▸ hs)⟩
  have two := ut.2.2.1.trans (card_le_card sub)
  obtain ⟨P,node⟩ := Ports.build tr hs two
  have y := P.resolve hT node hs sn (fun _ m _ e => clusters_compat hT hW m (.inl rfl) e)
  have x := P.resolve hW node hs sn (fun _ m _ e => clusters_compat hT hW m (.inr rfl) e)
  have dis : Disjoint (P.view W) (P.view T) := by
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨good,wa⟩ := P.mem_view.mp ha
    have ta := (P.mem_view.mp hb).2
    exact P.absent node good (mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨ta,wa⟩)))
  refine ⟨_,hw s hs two,P,x,y,?_,dis⟩
  intro eq
  rcases y u ht with inside|m
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp inside
    rw [← eq] at hv
    exact hu (P.mem_view.mp hv).2
  obtain ⟨i,hi,m⟩ := mem_biUnion.mp m
  rcases P.fr_iff.mp (mem_filter.mp m).2 with z|z
  · by_cases e : i = 0
    · rw [e,node.1] at z
      obtain ⟨j,hj⟩ := card_pos.mp (show 0 < u.card by have := ut.2.2.1; omega)
      exact (mem_sdiff.mp (z hj)).2 (sub hj)
    obtain ⟨a,b⟩ := child (node.2.1 _ hi e)
    exact low _ a z b
  have e : i = 0 := by
    by_contra ne
    exact disjoint_left.mp (P.separate _ hi _ P.zero ne)
      (z (mem_sdiff.mpr ⟨hT.anchor,ut.2.1⟩)) P.root
  rw [e,node.1] at z
  obtain ⟨j,hj,bad⟩ := (Finset.ssubset_iff_of_subset sub).mp small
  exact (mem_sdiff.mp (z (mem_sdiff.mpr ⟨sn hj,bad⟩))).2 hj

theorem any_width (n : ℕ) (T W : Topology) (hT : binary n T) (hW : binary n W) :
    widthAtMost n n T W := by
  intro s hs two
  have tree := consensus hT hW
  have d : (↑(children (clusters n T W) s) : Set _).PairwiseDisjoint id :=
    fun _ a _ b => tree.apart a b
  have eq := card_biUnion d
  have le : (children (clusters n T W) s).card ≤ s.card := by
    have z := sum_le_sum (s := children (clusters n T W) s)
      (f := fun _ => (1 : ℕ)) (g := fun a => (id a).card)
      (fun a ha => card_pos.mpr (tree.live _ (child ha).1))
    rw [← eq] at z
    have sub : (children (clusters n T W) s).biUnion id ⊆ s := by
      intro x hx
      obtain ⟨a,ha,m⟩ := mem_biUnion.mp hx
      exact (child ha).2.1 m
    simpa using z.trans (card_le_card sub)
  have u := card_le_card (tree.inside _ hs)
  rw [card_erase_of_mem hT.anchor,«universe»,card_range] at u
  omega

end BNNICertificates
