module

public import FoldingGap.Small
public import FoldingGap.Ceiling

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Span

variable (b : Span)

def child : b.tiny.Code := .node ⟨b.q,b.tiny_mixed b.q⟩

theorem entry : b.tiny.network.top = .node ⟨b.top,b.tiny_good.root⟩ :=
  Gene.entry_eq b.tiny_good

theorem through (a : b.Label) : Arc b.tiny.network b.child (b.tiny.gate a) :=
  (b.tiny.exposed _ _).mpr (Or.inl (by simp [tiny,q]))

theorem path (a : b.Label) : Reach b.tiny.network b.child (.tip a) :=
  (Relation.ReflTransGen.single (b.through a)).trans (b.tiny.terminal_path a)

theorem positive_shape (p : b.pos = true) :
    Arc b.tiny.network b.tiny.network.top b.child ∧
    Arc b.tiny.network b.tiny.network.top (b.tiny.gate b.z) := by
  rw [b.entry]
  exact ⟨(b.tiny.internal _ _).mpr (by simp [tiny,top,p]),
    (b.tiny.exposed _ _).mpr (Or.inl (by simp [tiny,top,p]))⟩

def fit : Placement b.Index b.tiny.Code where
  head i := if b.pos = true ∧ i.val = 0 then b.child else b.tiny.network.top
  tail i := if b.pos = true ∧ i.val = 0 then b.child else
    if b.pos = true ∧ i.val = 1 then b.tiny.network.top else .plant

theorem realizes : Fits b.comb b.tiny.network b.fit := by
  have ok := b.tiny_good.valid
  have start : Arc b.tiny.network .plant b.tiny.network.top := ok.root_to.mpr rfl
  have h0 (i : b.Index) (p : b.pos = true) (e : i.val = 0) :
      b.fit.head i = b.child ∧ b.fit.tail i = b.child := by simp [fit,p,e]
  have h1 (i : b.Index) (p : b.pos = true) (e : i.val = 1) :
      b.fit.head i = b.tiny.network.top ∧ b.fit.tail i = b.tiny.network.top := by
    simp [fit,p,e]
  have h2 (i : b.Index) (x : ¬b.comb.spec i) :
      b.fit.head i = b.tiny.network.top ∧ b.fit.tail i = .plant := by
    change ¬(b.pos = true ∧ i.val ≤ 1) at x
    have f : ¬(b.pos = true ∧ i.val = 0) := fun h => x ⟨h.1,by rw [h.2]; decide⟩
    have g : ¬(b.pos = true ∧ i.val = 1) := fun h => x ⟨h.1,h.2.le⟩
    simp only [fit,ite_eq_right f,ite_eq_right g,and_self]
  constructor
  · intro i
    split
    · rename_i h
      obtain ⟨p,q⟩ := h
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp q with e|e
      · exact (h0 i p e).2.trans (h0 i p e).1.symm
      · exact (h1 i p e).2.trans (h1 i p e).1.symm
    · rename_i h
      rw [(h2 i h).1,(h2 i h).2]
      exact start
  · intro i h
    obtain ⟨p,q⟩ := h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp q with e|e
    · rw [(h0 i p e).1]
      exact ⟨_,_,Or.inl ⟨b.z,by simp [comb,e],rfl⟩,Or.inl ⟨b.o,by simp [comb,e],rfl⟩,
        _,_,b.through b.z,b.through b.o,fun eq => (by simp [z,o] : b.z ≠ b.o)
          (b.tiny.gate_injective eq),b.tiny.terminal_path _,b.tiny.terminal_path _⟩
    · rw [(h1 i p e).1]
      have t := b.repeatable p
      exact ⟨_,b.child,Or.inl ⟨b.z,by simp [comb,e,single,t.ne',z],rfl⟩,
        Or.inr ⟨b.base,(b.sequence i b.base).mpr e,(h0 b.base p rfl).1⟩,
        _,_,(b.positive_shape p).2,(b.positive_shape p).1,b.tiny.not_node _ _,
        b.tiny.terminal_path _,Relation.ReflTransGen.refl⟩
  · intro i j h
    rw [b.sequence] at h
    by_cases sp : b.comb.spec i
    · obtain ⟨p,q⟩ := sp
      rw [Ordered,(h1 i p (by omega)).1,(h0 j p (by omega)).1,(h0 j p (by omega)).2]
      have a := (b.positive_shape p).1
      exact Or.inr ⟨Relation.ReflTransGen.single a,
        fun _ _ eq => (ok.increases _ _ a).ne (congrArg _ eq)⟩
    · have x := h2 i sp
      by_cases spec : b.comb.spec j
      · obtain ⟨p,q⟩ := spec
        have e : j.val = 1 := by
          by_contra ne
          exact sp ⟨p,by omega⟩
        exact Or.inr ⟨by rw [x.1,(h1 j p e).2],fun t => (sp t).elim⟩
      · have y := h2 j spec
        exact Or.inl ⟨sp,spec,x.1.trans y.1.symm,x.2.trans y.2.symm⟩
  · intro i a _
    simp only [fit]
    split
    · exact ⟨b.path a,fun _ eq => by cases eq⟩
    · exact ⟨ok.from_top (ok.root_not_leaf a).symm,fun _ eq =>
        ok.leaf_not_tree a (eq ▸ (show TreePoint _ _ from ok.top_branches))⟩


end Span

end FoldingGap
