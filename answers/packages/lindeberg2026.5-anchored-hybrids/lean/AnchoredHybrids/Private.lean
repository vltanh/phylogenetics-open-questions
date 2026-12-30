module

public import AnchoredHybrids.Frame

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

namespace Proof

variable {V : Type*} [DecidableEq V] {g h : DAG V} {u v w x y z a b c : V}
  {W S T : Finset V}

open scoped Classical

lemma only_parent {g : DAG V} {u p q : V} (hn : ¬ Hybrid g u)
    (e : Edge g p u) (f : Edge g q u) : p = q :=
  by_contra fun ne => hn (hybrid_edge_iff.mpr ⟨p,q,e,f,ne⟩)

variable [Fintype V]

namespace Frame

lemma missing (h : Frame g W S) (e : Edge (thin g (S.erase u)) a b)
    (p : Descends g a x) (hmiss : x ∉ S.erase u) : x = u := by
  have hs := (mem_erase.mp (thin_inside e).1).2
  exact by_contra fun ne => hmiss (mem_erase.mpr ⟨ne,h.active.on_path hs p⟩)

lemma to_middle (h : Frame g W S) (e : Edge (thin g (S.erase u)) a b)
    (p : Descends g a u) (q : Descends g u b) : Edge g a u := by
  obtain ⟨ha,hb⟩ := thin_inside e
  obtain ⟨x,hx,f⟩ := (ReflTransGen.cases_tail p).resolve_left (mem_erase.mp ha).1.symm
  by_cases hm : x ∈ S.erase u
  · rcases gap_cases e hm hx (down (.single f) q) with he | he
    · exact he ▸ f
    have hxu : x = u := antisymm_down (.single f) (he ▸ q)
    exact (edge_ne f hxu).elim
  exact (edge_ne f (h.missing e hx hm)).elim

lemma from_middle (h : Frame g W S) (e : Edge (thin g (S.erase u)) a b)
    (p : Descends g a u) (q : Descends g u b) : Edge g u b := by
  obtain ⟨ha,hb⟩ := thin_inside e
  obtain ⟨x,f,hx⟩ := (ReflTransGen.cases_head q).resolve_left (mem_erase.mp hb).1.symm
  have px := down p (show Descends g u x from .single f)
  by_cases hm : x ∈ S.erase u
  · rcases gap_cases e hm px hx with he | he
    · have hux : u = x := antisymm_down (.single f) (he ▸ p)
      exact (edge_ne f hux).elim
    exact he ▸ f
  exact (edge_ne f (h.missing e px hm).symm).elim

lemma find_private (h : Frame g W S) (hu : u ∈ S) (hn : u ∉ W) :
    ∃ a b, Edge (thin g (S.erase u)) a b ∧ Edge g a u ∧ Edge g u b := by
  have hex : ∃ a b, Edge (thin g (S.erase u)) a b ∧ ¬ Edge g a b := by
    by_contra! all
    exact h.minimal _ (erase_ssubset hu) (subset_erase.mpr ⟨h.marks,hn⟩)
      (subgraph_slim all)
  obtain ⟨a,b,e,noe⟩ := hex
  have he : ∃ z, Descends g a z ∧ Descends g z b ∧ z ∉ S.erase u := by
    by_contra! he
    exact noe (direct_if e (fun z x y => he z x y))
  obtain ⟨z,p,q,hz⟩ := he
  have eq := h.missing e p hz
  subst z
  exact ⟨a,b,e,h.to_middle e p q,h.from_middle e p q⟩

lemma parent_hybrid (h : Frame g W S) (hu : u ∈ S) (hn : u ∉ W)
    (hplain : ¬ Hybrid g u) (e : Edge g a u) : Hybrid g a := by
  by_contra hp
  have bar : Barrier g (S.erase u) a := by
    intro x y z k p q hz
    have he := h.missing k p hz
    subst z
    exact .inl (only_parent hplain (h.to_middle k p q) e)
  apply h.minimal _ (erase_ssubset hu) (subset_erase.mpr ⟨h.marks,hn⟩)
  apply bar.slim
  intro hg
  obtain ⟨x,y,ex,ey,ne⟩ := hybrid_edge_iff.mp hg
  have unchanged {v : V} (f : Edge (thin g (S.erase u)) v a) : Edge g v a := by
    apply direct_if f
    intro z p q
    by_contra hz
    have he := h.missing f p hz
    subst z
    exact edge_ne e (antisymm_down (.single e) q)
  exact hp (hybrid_edge_iff.mpr ⟨x,y,unchanged ex,unchanged ey,ne⟩)

lemma private_ends (h : Frame g W S) (hu : u ∈ S) (hn : u ∉ W)
    (hplain : ¬ Hybrid g u) :
    ∃ a b, Hybrid g a ∧ (b ∈ W ∨ Hybrid g b) ∧ Edge g a u ∧ Edge g u b ∧
      ∀ v, Edge g a v → Edge g v b → v = u := by
  obtain ⟨a,b,e,p,q⟩ := h.find_private hu hn
  refine ⟨a,b,h.parent_hybrid hu hn hplain p,?_,p,q,?_⟩
  · by_cases hb : b ∈ W
    · exact .inl hb
    exact .inr (by_contra fun n => hplain (h.parent_hybrid (h.active q).2 hb n q))
  intro v l r
  by_cases hv : v ∈ S.erase u
  · rcases gap_cases e hv (.single l) (.single r) with he | he
    · exact (edge_ne l he.symm).elim
    exact (edge_ne r he).elim
  exact h.missing e (.single l) hv

end Frame

end Proof

end AnchoredHybridsDraft
