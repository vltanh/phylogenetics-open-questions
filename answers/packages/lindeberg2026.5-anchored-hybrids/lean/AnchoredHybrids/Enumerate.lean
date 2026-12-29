module

public import AnchoredHybrids.Size

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

namespace Proof

variable {V : Type*} [DecidableEq V] {g h : DAG V} {u v w x y z a b c : V}
  {W S T : Finset V}

open scoped Classical

variable {U : Type*} [DecidableEq U] [Fintype U] {f : U ↪ V} {i j : U}

noncomputable def induced (g : DAG V) (f : U ↪ V) : DAG U := by
  let arcs := univ.filter fun p : U × U => Edge g (f p.1) (f p.2)
  have lift {a b : U} (e : TransGen (fun x y => (x,y) ∈ arcs) a b) :
      TransGen (Edge g) (f a) (f b) := by
    induction e with
    | single e => exact .single (mem_filter.mp e).2
    | tail _ e ih => exact ih.tail (mem_filter.mp e).2
  exact ⟨arcs,fun _ t => g.acyclic _ (lift t)⟩

@[simp] lemma induced_edge : Edge (induced g f) i j ↔ Edge g (f i) (f j) := by
  exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

lemma induced_hybrid (h : Hybrid (induced g f) i) : Hybrid g (f i) := by
  obtain ⟨p,q,e,k,ne⟩ := hybrid_edge_iff.mp h
  exact hybrid_edge_iff.mpr ⟨_,_,induced_edge.mp e,induced_edge.mp k,
    fun he => ne (f.injective he)⟩

lemma induced_peer (h : Together (induced g f) i j) : Together g (f i) (f j) := by
  intro P hs hi hj
  have hs' : SingleDelete (P ∘ f) := fun _ _ hx hy => f.injective (hs hx hy)
  have t := h _ hs' hi hj
  clear h hj
  induction t with
  | refl => exact .refl
  | tail _ e ih =>
    exact ReflTransGen.tail ih ⟨e.1,e.2.1,e.2.2.imp induced_edge.mp induced_edge.mp⟩

lemma induced_slim [Fintype V] (g : DAG V) (f : U ↪ V) : Slimmer (induced g f) g :=
  charge_map f f.injective (fun _ => induced_hybrid) (fun _ _ _ _ => induced_peer)

lemma induced_lift (p : Descends (induced g f) i j) : Descends g (f i) (f j) :=
  ReflTransGen.lift (p:=Edge g) f (fun _ _ h => induced_edge.mp h) _ _ p

lemma induced_lower (h : ∀ x y, Edge g x y → ∃ j, f j = y)
    (p : Descends g (f i) (f j)) : Descends (induced g f) i j := by
  have path {y : V} (t : Descends g (f i) y) :
      ∃ k, f k = y ∧ Descends (induced g f) i k := by
    induction t with
    | refl => exact ⟨i,rfl,.refl⟩
    | tail _ e ih =>
      obtain ⟨k,rfl,q⟩ := ih
      obtain ⟨l,rfl⟩ := h _ _ e
      exact ⟨l,rfl,ReflTransGen.tail q (induced_edge.mpr e)⟩
  obtain ⟨k,he,t⟩ := path p
  exact f.injective he ▸ t

lemma number_subset [Fintype V] (g : DAG V) (T : Finset V) :
    ∃ (h : DAG (Fin T.card)) (e : Fin T.card ↪ V),
      (∀ v, v ∈ T ↔ ∃ i, e i = v) ∧
      (∀ i j, Descends h i j ↔ Descends g (e i) (e j)) ∧
      Slimmer h (thin g T) := by
  let eqv := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let e : Fin T.card ↪ V := ⟨fun i => (eqv i).val,
    fun _ _ h => eqv.injective (Subtype.ext h)⟩
  have onto (v : V) : v ∈ T ↔ ∃ i, e i = v := by
    constructor
    · intro hv
      obtain ⟨i,hi⟩ := eqv.surjective ⟨v,hv⟩
      exact ⟨i,congrArg Subtype.val hi⟩
    rintro ⟨i,rfl⟩
    exact (eqv i).property
  refine ⟨induced (thin g T) e,e,onto,?_,induced_slim _ _⟩
  intro i j
  rw [← thin_path (g:=g) (T:=T) (x:=e i) (y:=e j) (eqv i).property (eqv j).property]
  exact ⟨induced_lift,induced_lower (fun x y p => (onto y).mp (thin_inside p).2)⟩

end Proof

end AnchoredHybridsDraft
