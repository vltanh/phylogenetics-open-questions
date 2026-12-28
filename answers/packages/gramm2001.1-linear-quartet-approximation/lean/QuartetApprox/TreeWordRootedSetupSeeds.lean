module
public import QuartetApprox.TreeWordRootedSetupData
@[expose] public section
namespace QuartetApprox.TreeWordRootedSetup
open WordProgram TreeWordClasses
open TreeWordRelabel (unary)

theorem seedRegisters_anchor {K b : Nat} (l : Layout K b) (h : WellFormed l)
    (xs : List (Fin b)) (r : RegisterFile K) (i : Fin b) :
    seedRegisters l xs r (l.anchor i)=if i∈xs then unary i.val else r (l.anchor i) := by
  induction xs generalizing r with
  | nil => rfl
  | cons j xs ih =>
    change seedRegisters l xs (Function.update r (l.anchor j) (unary j.val)) (l.anchor i)=_
    rw [ih]
    have equal : l.anchor i=l.anchor j ↔ i=j := by
      constructor
      · intro he; exact Sum.inr.inj (h.saved_injective he)
      · intro he; rw [he]
    by_cases hx : i∈xs <;> by_cases same : i=j <;> simp_all [Function.update]

theorem seedRegisters_frame {K b : Nat} (l : Layout K b) (xs : List (Fin b)) (r : RegisterFile K)
    (j : Fin (K+1)) (outside : ∀ i∈xs,j≠l.anchor i) : seedRegisters l xs r j=r j := by
  induction xs generalizing r with
  | nil => rfl
  | cons i xs ih =>
    change seedRegisters l xs (Function.update r (l.anchor i) (unary i.val)) j=r j
    rw [ih (Function.update r (l.anchor i) (unary i.val)) (fun k hk => outside k (List.mem_cons_of_mem i hk))]
    exact Function.update_of_ne (outside i List.mem_cons_self) _ _

theorem seeds_runs {K b : Nat} (l : Layout K b) (S : Nat) (bS : b≤S)
    (r : RegisterFile K) (small : WordBound S r) :
    (seedProgram l).Runs (b*(10*(S+1)+1)+1) r (fun final =>
      final=seedRegisters l (List.finRange b) r ∧ WordBound S final) := by
  have hh := chain_runs (fun i : Fin b => TreeWordWriteUnary.program b ⟨i.val,by omega⟩ (l.anchor i))
    (fun i r => Function.update r (l.anchor i) (unary i.val))
    (fun expected actual => actual=expected ∧ WordBound S actual) (10*(S+1)) (by
      intro i expected actual hp
      rcases hp with ⟨rfl,hsmall⟩
      exact TreeWordWriteUnary.runs_write b ⟨i.val,by omega⟩ (l.anchor i) S bS actual hsmall)
    (List.finRange b) r r ⟨rfl,small⟩
  simpa only [seedProgram,seedRegisters,List.length_finRange] using hh

end QuartetApprox.TreeWordRootedSetup
