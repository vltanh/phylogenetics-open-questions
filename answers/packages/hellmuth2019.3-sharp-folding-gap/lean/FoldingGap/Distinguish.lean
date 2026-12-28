module

public import FoldingGap.Proper
public import FoldingGap.FigTriples

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Figure
variable {V : Type} {N : Graph V Tax}

theorem sampled (i : Fin 12) :
    trial (samples i).1 (samples i).2.1 (samples i).2.2 := by
  fin_cases i <;> constructor
  all_goals first | simp only [Gene.informative, Three, input]; decide | unfold requests; decide

theorem locked (ok : Multi N) (showing : Covers input N) {a b c : Tax}
    (h : trial a b c) : Locked N a b := by
  intro r U zone x y
  have closed : ClosedOn requests (fun d => U (N.leaf d)) := by
    intro u v w e
    have inf : input.informative u v w ∧ input.informative v w u := by
      simp only [requests,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at e
      rcases e with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
        constructor <;> simp only [Gene.informative,Three,input] <;> decide
    exact zone.implications ok (showing _ _ _ inf.1) (showing _ _ _ inf.2)
  obtain ⟨d,e|e⟩ := h.2
  · exact spans _ closed _ _ _ e (.inl ⟨x,y⟩)
  · exact spans _ closed _ _ _ e (.inr ⟨x,y⟩)

theorem test (ok : Multi N) (showing : Covers input N) (i : Fin 12) :
    ∃ z F, ProperSide N z F ∧ F (N.leaf (samples i).1) ∧
      F (N.leaf (samples i).2.1) ∧ ¬F (N.leaf (samples i).2.2) := by
  obtain ⟨h,z,F,s,x,y,n⟩ := showing _ _ _ (sampled i).1
  exact ⟨z,F,⟨s,_,_,_,h,locked ok showing (sampled i),x,y,n⟩,x,y,n⟩

theorem misses (ok : Multi N) (showing : Covers input N) (a : Tax) :
    ∃ z F, ProperSide N z F ∧ ¬F (N.leaf a) := by
  have t : ∀ j, ∃ i, j = (samples i).2.2 := by decide
  obtain ⟨i,rfl⟩ := t a
  obtain ⟨z,F,s,_,_,n⟩ := test ok showing i
  exact ⟨z,F,s,n⟩

theorem has (ok : Multi N) (showing : Covers input N) (a : Tax) :
    ∃ z F, ProperSide N z F ∧ F (N.leaf a) := by
  have t : ∀ j, ∃ i, j = (samples i).1 ∨ j = (samples i).2.1 := by decide
  obtain ⟨i,h⟩ := t a
  obtain ⟨z,F,s,x,y,_⟩ := test ok showing i
  exact ⟨z,F,s,h.elim (fun e => e.symm ▸ x) (fun e => e.symm ▸ y)⟩

theorem distinguish (ok : Multi N) (showing : Covers input N) (a b : Tax)
    (d : a ≠ b) : ∃ z F, ProperSide N z F ∧ ¬ (F (N.leaf a) ↔ F (N.leaf b)) := by
  have t : ∀ x y : Tax, x ≠ y → ∃ i,
      ((x = (samples i).1 ∨ x = (samples i).2.1) ∧ y = (samples i).2.2) ∨
      ((y = (samples i).1 ∨ y = (samples i).2.1) ∧ x = (samples i).2.2) := by decide
  obtain ⟨i,h⟩ := t a b d
  obtain ⟨z,F,s,x,y,n⟩ := test ok showing i
  refine ⟨z,F,s,?_⟩
  rcases h with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩ <;> tauto

theorem separate_positions (ok : Multi N) (showing : Covers input N) (a b : Option Tax)
    (d : a ≠ b) : ∃ z F, ProperSide N z F ∧ ¬ (F (anchored N a) ↔ F (anchored N b)) := by
  cases a <;> cases b
  · exact (d rfl).elim
  · rename_i b
    obtain ⟨z,F,s,h⟩ := has ok showing b
    exact ⟨z,F,s,fun e => s.crown ok (e.mpr ((s.periphery ok b).mpr h))⟩
  · rename_i a
    obtain ⟨z,F,s,h⟩ := has ok showing a
    exact ⟨z,F,s,fun e => s.crown ok (e.mp ((s.periphery ok a).mpr h))⟩
  · rename_i a b
    obtain ⟨z,F,s,h⟩ := distinguish ok showing a b (fun e => d (congrArg some e))
    exact ⟨z,F,s,fun e => h (((s.periphery ok a).symm.trans e).trans (s.periphery ok b))⟩

end Figure

end FoldingGap
