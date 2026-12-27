module

public import AnchoredHybrids.Completion

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

namespace Proof

variable {I X V : Type*} [Fintype I] [DecidableEq I] [PartialOrder I] [DecidableLE I]
  [DecidableEq V]

lemma raw_of_completed
    {A : Prescription I X} {m : X → Finset I} (ha : AllIncomparable I)
    {g : DAG V} {row : I ↪ V} {leaf : LeafLabel I X ↪ V} (hc : Completes A m)
    (h : RealizesAnchored m g row leaf) : Realizes (Demands A) g leaf := by
  refine ⟨h.1,?_⟩
  intro p q e
  cases e with
  | own i b =>
    have pos := (h.2.2 i).2 (anchor i b)
    rw [ite_eq_left (show i ∈ Augmented m (anchor i b) from in_principal.mpr le_rfl)] at pos
    exact make_test (Demands.own i b) (self_lca _ _) (h.2.2 i).1 pos.1 pos.2.symm
  | apart i j b ne =>
    have hn : i ∉ Augmented m (anchor j b) := fun hi => ne (ha j i (in_principal.mp hi)).symm
    have neg := (h.2.2 i).2 (anchor j b)
    rw [ite_eq_right hn] at neg
    obtain ⟨t,ht,he,hn⟩ := neg
    exact make_test (Demands.apart i j b ne) (h.2.2 i).1 ht he hn.symm
  | yes i x y =>
    have pos := (h.2.2 i).2 (.inl x)
    rw [ite_eq_left (show i ∈ Augmented m (.inl x) from (hc i x).1 y)] at pos
    exact make_test (Demands.yes i x y) (self_lca _ _) (h.2.2 i).1 pos.1 pos.2.symm
  | no i x n =>
    have neg := (h.2.2 i).2 (.inl x)
    rw [ite_eq_right (show i ∉ Augmented m (.inl x) from (hc i x).2 n)] at neg
    obtain ⟨t,ht,he,hn⟩ := neg
    exact make_test (Demands.no i x n) (h.2.2 i).1 ht he hn.symm

variable [Fintype X]

/-- `thm:completion` -/
theorem completion_upper (A : Prescription I X) (ha : AllIncomparable I)
    (m : X → Finset I) (hc : Completes A m) (hne : Nonempty (LeafLabel I X)) :
    ∃ (n : ℕ) (g : DAG (Fin n)) (leaf : LeafLabel I X ↪ Fin n),
      Rooted g ∧ Realizes (Demands A) g leaf ∧
      HybridCount g = (MixedSignatures m).card ∧ Level g = BlockBudget m := by
  obtain ⟨n,g,row,leaf,hr,h,hc',hb⟩ := antichain_simultaneous_optimum m ha hne
  exact ⟨n,g,leaf,hr,raw_of_completed ha hc h,hc',hb⟩

/-- `thm:completion` -/
theorem completion_iff (A : Prescription I X) (ha : AllIncomparable I)
    (hne : Nonempty (LeafLabel I X)) (globalLimit blockLimit : ℕ) (network : Bool) :
    (∃ (n : ℕ) (g : DAG (Fin n)) (leaf : LeafLabel I X ↪ Fin n),
      (network = true → Rooted g) ∧ Realizes (Demands A) g leaf ∧
        HybridCount g ≤ globalLimit ∧ Level g ≤ blockLimit) ↔
    ∃ m : X → Finset I, Completes A m ∧
      (MixedSignatures m).card ≤ globalLimit ∧ BlockBudget m ≤ blockLimit := by
  constructor
  · rintro ⟨_,g,leaf,_,h,hg,hb⟩
    obtain ⟨m,hc,hg',hb'⟩ := completion_lower A ha g leaf h
    exact ⟨m,hc,hg'.trans hg,hb'.trans hb⟩
  rintro ⟨m,hc,hg,hb⟩
  obtain ⟨n,g,leaf,hr,h,hg',hb'⟩ := completion_upper A ha m hc hne
  exact ⟨n,g,leaf,fun _ => hr,h,hg'.le.trans hg,hb'.le.trans hb⟩

end Proof

end AnchoredHybridsDraft
