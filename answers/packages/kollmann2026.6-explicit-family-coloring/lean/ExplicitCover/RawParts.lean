module

public import ExplicitCover.RawLift

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover.Raw
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {B H T U P : Network} {a b c x y : ℕ}

lemma Link.build (h : B.Link x H) (ht : B.Part T) (hu : H.Part U)
    (hx : x ∈ T.leaves) : (B.fill x H).Part (T.fill x U) := by
  have k := (h.top_sub ht.below.nodes hx).bottom_sub hu.below.nodes
  refine ⟨⟨by simp [fill,ht.below.1,hu.below.1],?_⟩,k.rooted ht.reach hu.reach,?_⟩
  · rintro ⟨a,b⟩ e
    apply fill_edge.mpr
    rcases fill_edge.mp e with ⟨v,hv,rfl⟩|he
    · exact .inl ⟨_,ht.below.edge hv,by rw [hu.below.1]⟩
    exact .inr (hu.below.edge he)
  rw [k.leaves,h.leaves]
  exact union_subset_union (erase_subset_erase _ ht.leaves) hu.leaves

lemma Link.build_display (h : B.Link x H) (hb : B.Binary) (hh : H.Binary)
    (ht : B.Display T) (hu : H.Display U) (hx : x ∈ T.leaves) :
    (B.fill x H).Display (T.fill x U) := by
  have ht' := ht.binary hb
  have hu' := hu.binary hh
  have k := (h.top_sub ht.nodes hx).bottom_sub hu.nodes
  refine ⟨(k.binary ht' hu').stable,?_⟩
  obtain ⟨_,P,hp,mt⟩ := ht
  obtain ⟨_,Q,hq,mu⟩ := hu
  rw [mt.leaves] at hx
  have j := (h.top_sub hp.below.nodes hx).bottom_sub hq.below.nodes
  exact ⟨_,h.build hp hq hx,j.move (hp.loose hb) hq.reach mt mu⟩

lemma Link.skip (h : B.Link x H) (ht : B.Part T) (hx : x ∉ T.leaves) :
    (B.fill x H).Part T := by
  have he : x ∉ T.nodes := by
    intro hv
    have ho := (mem_leaf.mp h.hole).2
    exact hx (mem_leaf.mpr ⟨hv,Nat.eq_zero_of_le_zero ((ht.below.out_le _).trans ho.le)⟩)
  have hr : B.root ≠ x := fun e => he ((ht.below.1.trans e) ▸ root_mem T)
  refine ⟨⟨ht.below.1.trans (remap_ne hr).symm,?_⟩,ht.reach,?_⟩
  · rintro ⟨a,b⟩ e
    have ne : b ≠ x := fun hb => he (hb ▸ E.right (N := T) e)
    exact fill_edge.mpr (.inl ⟨_,ht.below.edge e,remap_ne ne⟩)
  rw [h.leaves]
  exact fun u hu => mem_union_left _ (mem_erase.mpr ⟨fun e => hx (e ▸ hu),ht.leaves hu⟩)

lemma Link.skip_display (h : B.Link x H) (ht : B.Display T) (hx : x ∉ T.leaves) :
    (B.fill x H).Display T := by
  obtain ⟨hs,P,hp,m⟩ := ht
  rw [m.leaves] at hx
  exact ⟨hs,P,h.skip hp hx,m⟩

end
end Network
end ExplicitCover.Raw
