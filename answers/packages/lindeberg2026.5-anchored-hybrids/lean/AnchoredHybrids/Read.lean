module

public import AnchoredHybrids.InputDefs
public import AnchoredHybrids.Force

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

namespace Proof

variable {I X Y V : Type*} {A : Prescription I X} [DecidableEq V]
  {g : DAG V} {leaf : LeafLabel I X ↪ V}

open scoped Classical

noncomputable def keyRank (p : Key I X) : ℕ :=
  if p.IsDiag then 0 else if ∃ i, p = rowKey i then 1 else 2

omit [DecidableEq V] in
lemma rank_row (i : I) : keyRank (rowKey i : Key I X) = 1 := by
  have hn : ¬ (rowKey i : Key I X).IsDiag := by simp [rowKey,anchor]
  simp only [keyRank,ite_eq_right hn]
  exact ite_eq_left (show ∃ j, (rowKey i : Key I X) = rowKey j from ⟨i,rfl⟩)

lemma rank_out {i : I} {x : LeafLabel I X} (hx : x ≠ anchor i false)
    (hy : x ≠ anchor i true) : keyRank s(anchor i false,x) = 2 := by
  have hn : ¬ s(anchor i false,x).IsDiag := fun he => hx (Sym2.mk_isDiag_iff.mp he).symm
  have hp : ¬ ∃ j, s(anchor i false,x) = rowKey j := by
    rintro ⟨j,hj⟩
    rcases Sym2.eq_iff.mp hj with ⟨h,k⟩ | ⟨h,_⟩
    · have he : i = j := (Prod.mk.inj (Sum.inr.inj h)).1
      exact hy (he ▸ k)
    simp [anchor] at h
  simp only [keyRank,ite_eq_right hn,ite_eq_right hp]

lemma demand_rank {p q : Key I X} (e : Demands A p q) : keyRank p < keyRank q := by
  cases e with
  | own i b =>
    rw [rank_row]
    simp [keyRank]
  | apart i j b hn =>
    rw [rank_row,rank_out (by simp [anchor,Ne.symm hn]) (by simp [anchor,Ne.symm hn])]
    decide
  | yes i x h =>
    rw [rank_row]
    simp [keyRank]
  | no i x h =>
    rw [rank_row,rank_out (by simp [anchor]) (by simp [anchor])]
    decide

lemma path_rank {p q : Key I X} (e : TransGen (Demands A) p q) : keyRank p < keyRank q := by
  induction e with
  | single h => exact demand_rank h
  | tail _ h ih => exact lt_trans ih (demand_rank h)

/-- `lem:raw` -/
theorem partial_acyclic (A : Prescription I X) (p : Key I X) :
    ¬ TransGen (Demands A) p p := by
  exact fun h => (lt_irrefl _ (path_rank h))

lemma label_lca {a b : Y} {f : Y ↪ V} {u : V} :
    LabelLCA g f s(a,b) u ↔ IsLCA g (f a) (f b) u := by
  constructor
  · rintro ⟨x,y,h,e⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact e
    exact ⟨e.2.1,e.1,fun v l r => e.2.2 v r l⟩
  exact fun h => ⟨a,b,rfl,h⟩

lemma unique_lca {a b u v : V} (h : IsLCA g a b u) (k : IsLCA g a b v) : u = v :=
  antisymm_down (k.2.2 _ h.1 h.2.1) (h.2.2 _ k.1 k.2.1)

lemma self_lca (g : DAG V) (x : V) : IsLCA g x x x := ⟨.refl,.refl,fun _ h _ => h⟩

lemma test_pair (h : Realizes (Demands A) g leaf)
    {a b c d : LeafLabel I X} (e : Demands A s(a,b) s(c,d)) :
    ∃ u v, IsLCA g (leaf a) (leaf b) u ∧ IsLCA g (leaf c) (leaf d) v ∧
      Descends g v u ∧ u ≠ v := by
  obtain ⟨u,v,hu,hv,hlt,_⟩ := h.2 _ _ e
  exact ⟨u,v,label_lca.mp hu,label_lca.mp hv,
    hlt (fun t => partial_acyclic A _ (t.tail e))⟩

lemma make_test {a b c d : LeafLabel I X} (e : Demands A s(a,b) s(c,d))
    {u v : V} (hu : IsLCA g (leaf a) (leaf b) u)
    (hv : IsLCA g (leaf c) (leaf d) v) (hvu : Descends g v u) (hne : u ≠ v) :
    ∃ x y, LabelLCA g leaf s(a,b) x ∧ LabelLCA g leaf s(c,d) y ∧
      (¬ TransGen (Demands A) s(c,d) s(a,b) → Descends g y x ∧ x ≠ y) ∧
      (TransGen (Demands A) s(c,d) s(a,b) → x = y) := by
  exact ⟨u,v,label_lca.mpr hu,label_lca.mpr hv,fun _ => ⟨hvu,hne⟩,
    fun t => (partial_acyclic A _ (t.tail e)).elim⟩

end Proof

end AnchoredHybridsDraft
