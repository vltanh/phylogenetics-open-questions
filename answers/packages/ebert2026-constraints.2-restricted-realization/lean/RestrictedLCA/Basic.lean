module

public import RestrictedLCA.Defs

@[expose] public noncomputable section

open RestrictedLCA
open scoped Classical

namespace RestrictedLCAProof

theorem root_rules_iff {X B : Type} [DecidableEq B] (part : X → B)
    (p q : X × X) (kind : Kind) :
    closedUnderRule part p q kind ↔ rootOK kind (atRoot part p q) := by
  by_cases a : part p.1 = part p.2 <;> by_cases b : part q.1 = part q.2 <;>
    by_cases c : part p.1 = part q.1 <;> cases kind <;>
    simp only [closedUnderRule, atRoot, pairBlock, a, b, c, ite_true, ite_false, rootOK] <;> grind

theorem anchor_sides (a b c : Finset Bool) (ha : a.Nonempty) (hb : b.Nonempty)
    (hc : c.Nonempty) (hac : Disjoint a c) (hbc : Disjoint b c) :
    ∃ t : Bool, a = {t} ∧ b = {t} ∧ c = {!t} := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  obtain ⟨z, hz⟩ := hc
  have hn := Finset.disjoint_left.mp hac
  have hm := Finset.disjoint_left.mp hbc
  have h : x ≠ z := fun h => hn hx (h.symm ▸ hz)
  have h' : y ≠ z := fun h => hm hy (h.symm ▸ hz)
  refine ⟨x, ?_, ?_, ?_⟩ <;> ext t <;> rw [Finset.mem_singleton] <;>
    cases x <;> cases y <;> cases z <;> cases t <;> simp_all

theorem exact_one_gadget (a b c : Bool) :
    (∃ z, boolEquality a b z false ∧ boolEquality z c true false) ↔
      bit a + bit b + bit c = 1 := by
  cases a <;> cases b <;> cases c <;> simp [boolEquality, bit]

theorem selector_gadget (a b c d : Bool) :
    (∃ z w, boolEquality a b z false ∧ boolEquality c d w false ∧ boolEquality z w true false) ↔
      bit a + bit b + bit c + bit d = 1 := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [boolEquality, bit]

theorem selector_forced (C : List Clause) :
    (∃ value, SelectorModel C true value) ∧
    ((∀ d value, SelectorModel C d value → d = true) ↔
      ¬ ∃ value, ∀ c ∈ C, clauseSum value c = 1) := by
  constructor
  · exact ⟨fun _ => false, fun _ _ => rfl⟩
  constructor
  · rintro h ⟨v,hv⟩
    have := h false v (by intro c hc; simpa [bit] using hv c hc)
    contradiction
  · intro h d v hv
    cases d with
    | true => rfl
    | false => exact (h ⟨v, fun c hc => by simpa [bit] using hv c hc⟩).elim

end RestrictedLCAProof
