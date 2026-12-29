module

public import AnchoredHybrids.Force

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

namespace Proof

variable {I X V : Type*} [Fintype I] [Fintype X] [Fintype V]
  [DecidableEq I] [PartialOrder I] [DecidableLE I] [DecidableEq V]

lemma mixed_exact {m : X → Finset I} {g : DAG V} {row : I ↪ V} {tip : X → V}
    (hx : ∀ x, ActualSignature g row (tip x) = m x)
    (hr : ∀ i, ActualSignature g row (row i) = Principal i)
    (s : Finset I) (hs : s ∈ MixedSignatures m) :
    ∃ v, Hybrid g v ∧ ActualSignature g row v = s ∧ Highest g row v := by
  classical
  obtain ⟨hm,hne,hp⟩ := mem_filter.mp hs
  obtain ⟨x,_,he⟩ := mem_image.mp hm
  obtain ⟨v,hv,hsig⟩ := exists_highest g row (tip x)
  have hvs := hsig.trans ((hx x).trans he)
  refine ⟨v,highest_hybrid hv (hvs.symm ▸ hne) ?_,hvs,hv⟩
  intro i h
  exact hp i (hvs.symm.trans (h ▸ hr i))

/-- `thm:global` -/
theorem mixed_signature_has_hybrid
    (m : X → Finset I) (g : DAG V) (row : I ↪ V) (leaf : LeafLabel I X ↪ V)
    (h : RealizesAnchored m g row leaf) (s : Finset I) (hs : s ∈ MixedSignatures m) :
    ∃ v, Hybrid g v ∧ ActualSignature g row v = s := by
  obtain ⟨hx,hr⟩ := anchored_constraints_force_signatures m g row leaf h
  obtain ⟨v,hv,hvs,_⟩ := mixed_exact (m:=m) (tip:=fun x => leaf (.inl x))
    (fun x => hx (.inl x)) hr s hs
  exact ⟨v,hv,hvs⟩

/-- `thm:global` -/
theorem anchored_global_lower
    (m : X → Finset I) (g : DAG V) (row : I ↪ V) (leaf : LeafLabel I X ↪ V)
    (h : RealizesAnchored m g row leaf) :
    (MixedSignatures m).card ≤ HybridCount g := by
  classical
  apply card_le_card_of_surjOn (ActualSignature g row)
  intro s hs
  obtain ⟨v,hv,he⟩ := mixed_signature_has_hybrid m g row leaf h s hs
  exact ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩,he⟩

section
variable {m : X → Finset I} {g : DAG V} {row : I ↪ V}
  {a b : I}

lemma mixed_separate (ha : AllIncomparable I) {s : Finset I} (hs : s ∈ MixedSignatures m) (a : I) :
    ∃ i ∈ s, i ≠ a := by
  classical
  obtain ⟨_,⟨j,hj⟩,hn⟩ := mem_filter.mp hs
  by_contra! h
  apply hn a
  ext k
  rw [in_principal]
  exact ⟨fun hk => (h k hk).symm.le,fun hk => (ha a k hk) ▸ (h j hj ▸ hj)⟩

omit [Fintype V] in
lemma row_incmp (ha : AllIncomparable I)
    (hr : ∀ i, ActualSignature g row (row i) = Principal i)
    (h : Descends g (row a) (row b)) : a = b := by
  have h' := in_sig.mpr h
  rw [hr,in_principal] at h'
  exact (ha b a h').symm

end

end Proof

end AnchoredHybridsDraft
