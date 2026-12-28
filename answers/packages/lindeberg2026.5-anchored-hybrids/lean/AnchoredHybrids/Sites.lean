module

public import AnchoredHybrids.Force

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

namespace Proof

variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq I]
  [PartialOrder I] [DecidableLE I] {m : X → Finset I} {hu : ∀ x, Upward (m x)}

open scoped Classical

noncomputable section

structure Table (I X : Type*) [PartialOrder I] [DecidableEq I] where
  data : X → Finset I
  up : ∀ x, Upward (data x)

variable {T : Table I X}

inductive Site (T : Table I X)
  | root
  | row (i : I)
  | gate (s : ↥(MixedSignatures T.data))
  | tip (x : LeafLabel I X)
  deriving Fintype

namespace Site

def above : Site T → Site T → Prop
  | root, _ => True
  | row i, row j => j ≤ i
  | row i, gate s => i ∈ s.val
  | row i, tip x => i ∈ Augmented T.data x
  | gate s, gate t => s = t
  | gate s, tip x => s.val = Augmented T.data x
  | tip x, tip y => x = y
  | _, _ => False

omit [Fintype X] in
lemma aug_up (hu : ∀ x, Upward (m x)) (x : LeafLabel I X) : Upward (Augmented m x) := by
  cases x with
  | inl y => exact hu y
  | inr a =>
    intro i hi j hij
    exact in_principal.mpr ((in_principal.mp hi).trans hij)

lemma gate_up (hu : ∀ x, Upward (m x)) (s : ↥(MixedSignatures m)) : Upward s.val := by
  obtain ⟨x,_,he⟩ := mem_image.mp (mem_filter.mp s.property).1
  exact he ▸ hu x

instance : PartialOrder (Site T) where
  le := above
  le_refl := by intro u; cases u <;> simp [above]
  le_antisymm := by
    intro u v
    cases u <;> cases v <;> simp [above]
    · exact fun a b => le_antisymm b a
    all_goals exact fun h _ => h
  le_trans := by
    intro u v w
    cases u <;> cases v <;> cases w <;> simp [above]
    · exact fun a b => b.trans a
    · exact fun a b => gate_up T.up _ _ b _ a
    · exact fun a b => aug_up T.up _ _ b _ a
    all_goals grind

lemma root_le (u : Site T) : root ≤ u := by
  change above root u
  simp [above]

lemma tip_last {x : LeafLabel I X} {u : Site T} (h : tip x ≤ u) : u = tip x := by
  change above _ _ at h
  cases u <;> simp [above] at *
  exact h.symm

lemma anchor_chain (hf : ForestOrder I) (i : I) {u v : Site T}
    (h : u ≤ row i) (k : v ≤ row i) : u ≤ v ∨ v ≤ u := by
  change above _ _ at h k
  change above u v ∨ above v u
  cases u <;> cases v <;> simp [above] at *
  exact (hf _ _ _ h k).symm

lemma pre_anchor {i : I} {b : Bool} {u : Site T}
    (h : u < tip (.inr (i,b))) : u ≤ row i := by
  have h₁ : above u (tip (.inr (i,b))) := h.le
  have h₂ : u ≠ tip (.inr (i,b)) := h.ne
  change above u (row i)
  cases u with
  | root => trivial
  | row j => exact in_principal.mp h₁
  | gate s => exact ((mem_filter.mp s.property).2.2 i h₁).elim
  | tip x => exact (h₂ (congrArg tip (show x = Sum.inr (i,b) from h₁))).elim

end Site

end

end Proof

end AnchoredHybridsDraft
