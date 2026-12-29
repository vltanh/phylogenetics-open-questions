module

public import AnchoredHybrids.ListedOrder
public import AnchoredHybrids.Completion

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

namespace Proof

variable {I X : Type*} [Fintype I] [DecidableEq I] [PartialOrder I] [DecidableLE I]
  {m : X → Finset I}

open scoped Classical

variable {V : Type*} [DecidableEq V] {g : DAG V} {leaf : LeafLabel I X ↪ V} {f : I → V}

lemma read_listed (h : Realizes (Listed m) g leaf)
    {a b c d : LeafLabel I X} (e : Listed m s(a,b) s(c,d)) :
    ∃ u v, IsLCA g (leaf a) (leaf b) u ∧ IsLCA g (leaf c) (leaf d) v ∧
      Descends g v u ∧ u ≠ v := by
  obtain ⟨u,v,hu,hv,hlt,_⟩ := h.2 _ _ e
  exact ⟨u,v,label_lca.mp hu,label_lca.mp hv,
    hlt (fun t => listed_acyclic m _ (t.tail e))⟩

lemma listed_marks (h : Realizes (Listed m) g leaf) : ∃ f, Marks g leaf f := by
  have ex (i : I) : ∃ v, IsLCA g (leaf (anchor i false)) (leaf (anchor i true)) v := by
    obtain ⟨_,v,_,hv,_⟩ := read_listed h (Listed.member i (anchor i false) (in_principal.mpr le_rfl))
    exact ⟨v,hv⟩
  exact Classical.axiomOfChoice ex

lemma listed_pos (h : Realizes (Listed m) g leaf) (hf : Marks g leaf f)
    {i : I} {x : LeafLabel I X} (hx : i ∈ Augmented m x) :
    Descends g (f i) (leaf x) ∧ f i ≠ leaf x := by
  obtain ⟨u,v,hu,hv,p,ne⟩ := read_listed h (Listed.member i x hx)
  have eu := unique_lca hu (self_lca _ _)
  have ev := unique_lca hv (hf i)
  subst u v
  exact ⟨p,ne.symm⟩

lemma listed_neg (h : Realizes (Listed m) g leaf) (hf : Marks g leaf f)
    {i : I} {x : LeafLabel I X} (hx : i ∉ Augmented m x) :
    ∃ c, IsLCA g (leaf (anchor i false)) (leaf x) c ∧ Descends g c (f i) ∧ c ≠ f i := by
  obtain ⟨u,v,hu,hv,p,ne⟩ := read_listed h (Listed.exclude i x hx)
  have eu := unique_lca hu (hf i)
  subst u
  exact ⟨v,hv,p,ne.symm⟩

lemma listed_reflect (h : Realizes (Listed m) g leaf) (hf : Marks g leaf f) {i j : I}
    (p : Descends g (f i) (f j)) : j ≤ i := by
  by_contra hn
  have out : i ∉ Augmented m (anchor j false) := fun hj => hn (in_principal.mp hj)
  exact outside (hf i).1 (listed_neg h hf out) (down p (hf j).1)

lemma emit_listed {a b c d : LeafLabel I X} (e : Listed m s(a,b) s(c,d))
    {u v : V} (hu : IsLCA g (leaf a) (leaf b) u)
    (hv : IsLCA g (leaf c) (leaf d) v) (hvu : Descends g v u) (hne : u ≠ v) :
    ∃ x y, LabelLCA g leaf s(a,b) x ∧ LabelLCA g leaf s(c,d) y ∧
      (¬ TransGen (Listed m) s(c,d) s(a,b) → Descends g y x ∧ x ≠ y) ∧
      (TransGen (Listed m) s(c,d) s(a,b) → x = y) := by
  exact ⟨u,v,label_lca.mpr hu,label_lca.mpr hv,fun _ => ⟨hvu,hne⟩,
    fun t => (listed_acyclic m _ (t.tail e)).elim⟩

/-- `lem:forcing` -/
theorem listed_iff (m : X → Finset I) (g : DAG V) (leaf : LeafLabel I X ↪ V) :
    Realizes (Listed m) g leaf ↔ ∃ row : I ↪ V, RealizesAnchored m g row leaf := by
  constructor
  · intro h
    obtain ⟨f,hf⟩ := listed_marks h
    have inj : Function.Injective f := by
      intro i j e
      exact le_antisymm (listed_reflect h hf (by rw [e]; exact .refl))
        (listed_reflect h hf (by rw [e]; exact .refl))
    refine ⟨⟨f,inj⟩,h.1,?_,fun i => ⟨hf i,?_⟩⟩
    · intro i j hij
      obtain ⟨u,v,hu,hv,p,_⟩ := read_listed h (Listed.above i j hij)
      have eu := unique_lca hu (hf i)
      have ev := unique_lca hv (hf j)
      subst u v
      exact p
    intro x
    split
    · exact listed_pos h hf ‹_›
    exact listed_neg h hf ‹_›
  rintro ⟨row,h⟩
  refine ⟨h.1,?_⟩
  intro p q e
  cases e with
  | member i x hx =>
    have ht := (h.2.2 i).2 x
    rw [ite_eq_left hx] at ht
    exact emit_listed (Listed.member i x hx) (self_lca _ _) (h.2.2 i).1 ht.1 ht.2.symm
  | exclude i x hx =>
    have ht := (h.2.2 i).2 x
    rw [ite_eq_right hx] at ht
    obtain ⟨v,hv,p,ne⟩ := ht
    exact emit_listed (Listed.exclude i x hx) (h.2.2 i).1 hv p ne.symm
  | above i j hij =>
    exact emit_listed (Listed.above i j hij) (h.2.2 i).1 (h.2.2 j).1 (h.2.1 _ _ hij)
      (fun he => hij.ne (row.injective he))

end Proof

end AnchoredHybridsDraft
