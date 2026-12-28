module

public import AnchoredHybrids.Diagram
public import AnchoredHybrids.Sites

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

namespace Proof

variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq I]
  [PartialOrder I] [DecidableLE I] {T : Table I X}
variable {V : Type*} [Fintype V] [DecidableEq V] {e : Site T ≃ V}

namespace Site

open scoped Classical

def rows (e : Site T ≃ V) : I ↪ V :=
  ⟨fun i => e (row i), by
    intro i j h
    exact row.inj (e.injective h)⟩

def tips (e : Site T ≃ V) : LeafLabel I X ↪ V :=
  ⟨fun x => e (tip x), by
    intro x y h
    exact tip.inj (e.injective h)⟩

lemma row_tip {i : I} {x : LeafLabel I X} :
    (row i : Site T) ≤ tip x ↔ i ∈ Augmented T.data x := Iff.rfl

lemma anchor_le (i : I) (b : Bool) : (row i : Site T) ≤ tip (.inr (i,b)) :=
  row_tip.mpr (in_principal.mpr le_rfl)

lemma gate_has_tip (s : ↥(MixedSignatures T.data)) :
    ∃ x, T.data x = s.val := by
  obtain ⟨x,_,h⟩ := mem_image.mp (mem_filter.mp s.property).1
  exact ⟨x,h⟩

lemma covers_tips (hne : Nonempty (LeafLabel I X)) (u : Site T) :
    ∃ x, u ≤ tip x := by
  cases u with
  | root => exact hne.elim (fun x => ⟨x,root_le _⟩)
  | row i => exact ⟨_,anchor_le i false⟩
  | gate s =>
    obtain ⟨x,hx⟩ := gate_has_tip s
    exact ⟨.inl x,hx.symm⟩
  | tip x => exact ⟨x,le_rfl⟩

lemma leaves (hne : Nonempty (LeafLabel I X)) (v : V) :
    Leaf (diagram e) v ↔ ∃ x, tips e x = v := by
  obtain ⟨u,rfl⟩ := e.surjective v
  rw [diagram_leaf]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := covers_tips hne u
    exact ⟨x,congrArg e (h _ hx)⟩
  rintro ⟨x,hx⟩
  have he : tip x = u := e.injective hx
  subst u
  exact fun _ h => tip_last h

lemma anchor_lca (i : I) :
    IsLCA (diagram e) (tips e (.inr (i,false))) (tips e (.inr (i,true))) (rows e i) := by
  refine diagram_lca (anchor_le i false) (anchor_le i true) ?_
  intro u h k
  apply pre_anchor (h.lt_of_ne ?_)
  intro he
  subst u
  exact (by simp : (tip (.inr (i,true)) : Site T) ≠ tip (.inr (i,false))) (tip_last k)

lemma outsider_lca (hf : ForestOrder I) (i : I) (x : LeafLabel I X)
    (hx : i ∉ Augmented T.data x) :
    ∃ c, IsLCA (diagram e) (tips e (.inr (i,false))) (tips e x) c ∧
      Descends (diagram e) c (rows e i) ∧ c ≠ rows e i := by
  let S := univ.filter (fun u : Site T => u ≤ row i ∧ u ≤ tip x)
  have hn : S.Nonempty := ⟨root,mem_filter.mpr ⟨mem_univ _,root_le _,root_le _⟩⟩
  obtain ⟨c,hc,hmax⟩ := Finset.exists_maximal hn
  obtain ⟨_,hci,hcx⟩ := mem_filter.mp hc
  refine ⟨e c,diagram_lca (hci.trans (anchor_le i false)) hcx ?_,diagram_path.mpr hci,?_⟩
  · intro u hu ku
    have hne : u ≠ tip (.inr (i,false)) := by
      intro he
      subst u
      exact hx (row_tip.mp ((anchor_le i false).trans ku))
    have hi := pre_anchor (hu.lt_of_ne hne)
    exact (anchor_chain hf i hi hci).elim id (hmax (mem_filter.mpr ⟨mem_univ _,hi,ku⟩))
  intro he
  have eq : c = row i := e.injective he
  subst c
  exact hx (row_tip.mp hcx)

lemma rooted (e : Site T ≃ V) : Rooted (diagram e) := by
  refine ⟨e root,?_⟩
  intro v
  obtain ⟨u,rfl⟩ := e.surjective v
  exact diagram_path.mpr (root_le _)

lemma realizes (hf : ForestOrder I) (hne : Nonempty (LeafLabel I X)) :
    RealizesAnchored T.data (diagram e) (rows e) (tips e) := by
  refine ⟨leaves hne,?_,fun i => ⟨anchor_lca i,?_⟩⟩
  · intro i j hij
    exact diagram_path.mpr (show (row j : Site T) ≤ row i from hij.le)
  intro x
  split
  · exact ⟨diagram_path.mpr (row_tip.mpr ‹_›),fun he => by cases e.injective he⟩
  exact outsider_lca hf i x ‹_›

end Site

end Proof

end AnchoredHybridsDraft
