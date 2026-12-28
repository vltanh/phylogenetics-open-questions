module

public import AnchoredHybrids.Barrier

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

namespace Proof

variable {V : Type*} [DecidableEq V] {g h : DAG V} {u v w x y z a b c : V}
  {W S T : Finset V}

open scoped Classical

variable [Fintype V]

def Between (g : DAG V) (W : Finset V) (u : V) : Prop :=
  ∃ x ∈ W, ∃ y ∈ W, Descends g x u ∧ Descends g u y

structure Frame (g : DAG V) (W S : Finset V) : Prop where
  active : Internal g S
  marks : W ⊆ S
  between : ∀ v ∈ S, Between g W v
  small : Level g ≤ W.card
  minimal : ∀ T ⊂ S, W ⊆ T → ¬ Slimmer (thin g T) g

lemma active_cost (h : Internal g S) : HybridCount g ≤ S.card := by
  apply card_le_card
  intro x hx
  obtain ⟨_,_,e,_,_⟩ := hybrid_edge_iff.mp (mem_filter.mp hx).2
  exact (h e).2

noncomputable def frames (g : DAG V) (W : Finset V) : Finset (Finset V) :=
  univ.filter fun S => W ⊆ S ∧ (∀ u ∈ S, Between g W u) ∧
    Slimmer (thin g S) g ∧ Level (thin g S) ≤ W.card

lemma has_frame (g : DAG V) (W : Finset V) : (frames g W).Nonempty := by
  have marked (u : V) (hu : u ∈ W) : Between g W u := ⟨u,hu,u,hu,.refl,.refl⟩
  by_cases big : W.card ≤ Level g
  · have hg := active_cost (internal_thin g W)
    have hl := (level_le_total _).trans hg
    exact ⟨W,mem_filter.mpr ⟨mem_univ _,Subset.rfl,marked,
      ⟨hg.trans (big.trans (level_le_total _)),hl.trans big⟩,hl⟩⟩
  let S := univ.filter (Between g W)
  have h : Slimmer (thin g S) g := by
    apply subgraph_slim
    intro x y e
    apply direct_if e
    intro z p q
    obtain ⟨hx,hy⟩ := thin_inside e
    obtain ⟨u,hu,_,_,hux,_⟩ := (mem_filter.mp hx).2
    obtain ⟨_,_,v,hv,_,hyv⟩ := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _,u,hu,v,hv,down hux p,down q hyv⟩
  exact ⟨S,mem_filter.mpr ⟨mem_univ _,fun _ hu => mem_filter.mpr ⟨mem_univ _,marked _ hu⟩,
    fun _ hu => (mem_filter.mp hu).2,h,h.2.trans (le_of_not_ge big)⟩⟩

lemma choose_frame (g : DAG V) (W : Finset V) :
    ∃ S, Frame (thin g S) W S ∧ Slimmer (thin g S) g := by
  obtain ⟨S,hs,hmin⟩ := Finset.exists_minimal (has_frame g W)
  obtain ⟨_,hw,hb,h,hsmall⟩ := mem_filter.mp hs
  refine ⟨S,⟨internal_thin g S,hw,?_,hsmall,?_⟩,h⟩
  · intro v hv
    obtain ⟨x,hx,y,hy,p,q⟩ := hb v hv
    exact ⟨x,hx,y,hy,thin_lower (hw hx) hv p,thin_lower hv (hw hy) q⟩
  intro T ht hw' cost
  obtain ⟨sub,not_sub⟩ := Finset.ssubset_def.mp ht
  rw [thin_nest sub] at cost
  exact not_sub (hmin (mem_filter.mpr ⟨mem_univ _,hw',fun _ hu => hb _ (sub hu),
    ⟨cost.1.trans h.1,cost.2.trans h.2⟩,cost.2.trans hsmall⟩) sub)

end Proof

end AnchoredHybridsDraft
