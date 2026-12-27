module

public import AnchoredHybrids.Read
public import AnchoredHybrids.Groups

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

namespace Proof

variable {I X Y V : Type*} {A : Prescription I X} [DecidableEq V]
  {g : DAG V} {leaf : LeafLabel I X ↪ V}

def Marks (g : DAG V) (leaf : LeafLabel I X ↪ V) (f : I → V) : Prop :=
  ∀ i, IsLCA g (leaf (anchor i false)) (leaf (anchor i true)) (f i)

lemma marked (h : Realizes (Demands A) g leaf) :
    ∃ f : I → V, Marks g leaf f := by
  have hex (i : I) : ∃ v, IsLCA g (leaf (anchor i false)) (leaf (anchor i true)) v := by
    obtain ⟨_,v,_,hv,_⟩ := test_pair h (Demands.own i false)
    exact ⟨v,hv⟩
  exact Classical.axiomOfChoice hex

lemma forbidden {f : I → V} (h : Realizes (Demands A) g leaf) (hf : Marks g leaf f)
    {i : I} {y : LeafLabel I X} (e : Demands A (rowKey i) s(anchor i false,y)) :
    ∃ t, IsLCA g (leaf (anchor i false)) (leaf y) t ∧ Descends g t (f i) ∧ t ≠ f i := by
  obtain ⟨u,v,hu,hv,hvu,hn⟩ := test_pair h e
  have he := unique_lca hu (hf i)
  subst u
  exact ⟨v,hv,hvu,hn.symm⟩

lemma forced_incmp {f : I → V} (h : Realizes (Demands A) g leaf) (hf : Marks g leaf f)
    {i j : I} (e : Descends g (f i) (f j)) : i = j := by
  by_contra ne
  exact outside (hf i).1 (forbidden h hf (Demands.apart i j false ne)) (down e (hf j).1)

lemma forced_tops {r : I ↪ V} (h : Realizes (Demands A) g leaf) (hf : Marks g leaf r) :
    LocalTops g r := by
  intro i j
  by_cases he : i = j
  · subst j
    exact ⟨r i,.refl,.refl⟩
  obtain ⟨u,hu,e,_⟩ := forbidden h hf (Demands.apart i j false he)
  obtain ⟨v,hv,d,_⟩ := forbidden h hf (Demands.apart j i false (Ne.symm he))
  exact ⟨u,e,down (hv.2.2 _ hu.2.1 hu.1) d⟩

variable [Fintype I] [DecidableEq I]

lemma recovered {r : I ↪ V} (h : Realizes (Demands A) g leaf) (hf : Marks g leaf r) :
    Completes A (fun x => ActualSignature g r (leaf (.inl x))) := by
  intro i x
  constructor
  · intro yes
    obtain ⟨u,v,hu,hv,hvu,_⟩ := test_pair h (Demands.yes i x yes)
    have he := unique_lca hv (hf i)
    subst v
    exact in_sig.mpr (down hvu hu.1)
  intro no hx
  exact outside (hf i).1 (forbidden h hf (Demands.no i x no)) (in_sig.mp hx)

variable [PartialOrder I] [DecidableLE I] [Fintype X] [Fintype V]

/-- `thm:completion` -/
theorem completion_lower (A : Prescription I X) (ha : AllIncomparable I)
    (g : DAG V) (leaf : LeafLabel I X ↪ V) (h : Realizes (Demands A) g leaf) :
    ∃ m : X → Finset I, Completes A m ∧
      (MixedSignatures m).card ≤ HybridCount g ∧ BlockBudget m ≤ Level g := by
  classical
  obtain ⟨f,hf⟩ := marked h
  let row : I ↪ V := ⟨f, fun _ _ he => forced_incmp h hf (by rw [he]; exact .refl)⟩
  let tip := fun x : X => leaf (.inl x)
  let m := fun x => ActualSignature g row (tip x)
  have hrow (i : I) : ActualSignature g row (row i) = Principal i := by
    ext j
    rw [in_sig,in_principal]
    refine ⟨fun d => (forced_incmp h (f:=row) hf d).symm.le,?_⟩
    intro le
    rw [ha i j le]
    exact .refl
  refine ⟨m,recovered (r:=row) h hf,?_,
    local_block_lower m ha g row tip hrow (forced_tops h hf) (fun _ => rfl)⟩
  apply card_le_card_of_surjOn (ActualSignature g row)
  intro s hs
  obtain ⟨v,hv,he,_⟩ := mixed_exact (tip:=tip) (m:=m) (fun _ => rfl) hrow s hs
  exact ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩,he⟩

end Proof

end AnchoredHybridsDraft
