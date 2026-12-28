module

public import AnchoredHybrids.Overlap

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

namespace Proof

variable {I X V : Type*} [Fintype I] [Fintype X] [Fintype V]
  [DecidableEq I] [PartialOrder I] [DecidableLE I] [DecidableEq V]

open scoped Classical

omit [Fintype I] [Fintype X] [PartialOrder I] [DecidableLE I] in
lemma overlap_rev {m : X → Finset I} {i j : I}
    (p : ReflTransGen (Overlap m) i j) : ReflTransGen (Overlap m) j i := by
  induction p with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨x,l,r⟩ := e
    exact ReflTransGen.head ⟨x,r,l⟩ ih

omit [Fintype V] in
lemma all_in_block {m : X → Finset I} {g : DAG V} {row : I ↪ V} {tip : X → V}
    (ha : AllIncomparable I) (hr : ∀ i, ActualSignature g row (row i) = Principal i)
    (ht : LocalTops g row) (hx : ∀ x, ActualSignature g row (tip x) = m x)
    {i : I} {s : Finset I} (hs : s ∈ MixedSignatures m)
    (hconn : ∀ j ∈ s, ReflTransGen (Overlap m) i j)
    {v : V} (hv : Highest g row v) (hsig : ActualSignature g row v = s) :
    Together g v (row i) := by
  obtain ⟨j,hj⟩ := (mem_filter.mp hs).2.1
  obtain ⟨k,hk,ne⟩ := mixed_separate ha hs j
  apply Together.join (a:=row k) (b:=row j)
  · exact highest_peer ha hr ht hv (in_sig.mp (hsig ▸ hk))
  · exact highest_peer ha hr ht hv (in_sig.mp (hsig ▸ hj))
  · exact row_chain ha hr ht hx (hconn k hk)
  · exact row_chain ha hr ht hx (hconn j hj)
  exact fun he => ne (row.injective he)

/-- `thm:block` -/
theorem local_block_lower (m : X → Finset I) (ha : AllIncomparable I) (g : DAG V)
    (row : I ↪ V) (tip : X → V)
    (hr : ∀ i, ActualSignature g row (row i) = Principal i)
    (ht : LocalTops g row) (hx : ∀ x, ActualSignature g row (tip x) = m x) :
    BlockBudget m ≤ Level g := by
  apply Finset.sup_le
  intro i _
  let S := (MixedSignatures m).filter fun s => ∀ j ∈ s, ReflTransGen (Overlap m) i j
  change S.card ≤ _
  by_cases hn : S.Nonempty
  · obtain ⟨s,hs⟩ := hn
    obtain ⟨hm,hc⟩ := mem_filter.mp hs
    obtain ⟨j,hj,hne⟩ := mixed_separate ha hm i
    have hij := hc j hj
    have block := common_block g (row i) (row j)
      (fun he => hne (row.injective he.symm)) (row_chain ha hr ht hx hij)
    apply le_trans _ (level_by_block block)
    apply card_le_card_of_surjOn (ActualSignature g row)
    intro t ht'
    obtain ⟨hm',hc'⟩ := mem_filter.mp ht'
    obtain ⟨v,hv,he,hhigh⟩ := mixed_exact hx hr t hm'
    refine ⟨v,mem_filter.mpr ⟨mem_around.mpr ⟨?_,?_⟩,hv⟩,he⟩
    · exact all_in_block ha hr ht hx hm' hc' hhigh he
    exact all_in_block ha hr ht hx hm'
      (fun k hk => (overlap_rev hij).trans (hc' k hk)) hhigh he
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
  exact Nat.zero_le _

omit [Fintype V] [Fintype X] in
lemma tops_of_anchors {g : DAG V} {row : I ↪ V} {leaf : LeafLabel I X ↪ V}
    {m : X → Finset I} (ha : AllIncomparable I) (h : RealizesAnchored m g row leaf) :
    LocalTops g row := by
  intro i j
  by_cases he : i = j
  · subst j
    exact ⟨row i,.refl,.refl⟩
  have outs (u v : I) (ne : u ≠ v) :
      ∃ t, IsLCA g (leaf (.inr (u,false))) (leaf (.inr (v,false))) t ∧
        Descends g t (row u) ∧ t ≠ row u := by
    have hn : u ∉ Augmented m (.inr (v,false) : LeafLabel I X) :=
      fun hmem => ne (ha v u (in_principal.mp hmem)).symm
    simpa only [ite_eq_right hn] using (h.2.2 u).2 (.inr (v,false))
  obtain ⟨u,hu,e,_⟩ := outs i j he
  obtain ⟨v,hv,f,_⟩ := outs j i (Ne.symm he)
  exact ⟨u,e,down (hv.2.2 _ hu.2.1 hu.1) f⟩

/-- `thm:block` -/
theorem dag_block_lower (m : X → Finset I) (ha : AllIncomparable I) (g : DAG V)
    (row : I ↪ V) (leaf : LeafLabel I X ↪ V)
    (h : RealizesAnchored m g row leaf) : BlockBudget m ≤ Level g := by
  obtain ⟨hx,hr⟩ := anchored_constraints_force_signatures m g row leaf h
  exact local_block_lower m ha g row (fun x => leaf (.inl x)) hr (tops_of_anchors ha h)
    (fun x => hx (.inl x))

/-- `thm:block` -/
theorem antichain_block_lower
    (m : X → Finset I) (ha : AllIncomparable I) (g : DAG V)
    (row : I ↪ V) (leaf : LeafLabel I X ↪ V)
    (h : RealizesAnchored m g row leaf) (hr : Rooted g) :
    BlockBudget m ≤ Level g := by
  obtain ⟨r,root⟩ := hr
  obtain ⟨hx,hrow⟩ := anchored_constraints_force_signatures m g row leaf h
  exact local_block_lower m ha g row (fun x => leaf (.inl x)) hrow
    (fun i j => ⟨r,root _,root _⟩) (fun x => hx (.inl x))

end Proof

end AnchoredHybridsDraft
