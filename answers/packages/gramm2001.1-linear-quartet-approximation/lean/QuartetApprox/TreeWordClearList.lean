module
public import QuartetApprox.TreeWordChain
public import QuartetApprox.MachineWordRangeFold
@[expose] public section
namespace QuartetApprox.TreeWordClearList
open WordProgram

def program {K : Nat} (xs : List (Fin (K+1))) := chain clearProgram xs
def registers {K : Nat} (xs : List (Fin (K+1))) (r : RegisterFile K) :=
  xs.foldl (fun r i => Function.update r i []) r

theorem registers_at {K : Nat} (xs : List (Fin (K+1))) (r : RegisterFile K) (i : Fin (K+1)) :
    registers xs r i=if i∈xs then [] else r i := by
  induction xs generalizing r with
  | nil => simp [registers]
  | cons j xs ih =>
    simp only [registers,List.foldl_cons] at ⊢
    change registers xs (Function.update r j []) i= _
    rw [ih]
    by_cases hx : i∈xs
    · simp [hx]
    · by_cases hj : i=j <;> simp [hx,hj,Function.update]

theorem runs_clear {K : Nat} (xs : List (Fin (K+1))) (S : Nat) (r : RegisterFile K) (small : WordBound S r) :
    (program xs).Runs (xs.length*(S+3)+1) r (fun final =>
      final=registers xs r ∧ WordBound S final) := by
  have hh := chain_runs clearProgram (fun i r => Function.update r i [])
    (fun expected actual => actual=expected ∧ WordBound S actual) (S+2) (by
      intro i expected actual hp
      rcases hp with ⟨rfl,hsmall⟩
      have hr : (clearProgram i).Runs ((actual i).length+2) actual (fun out =>
          out=Function.update actual i [] ∧ WordBound S out) :=
        ⟨_,eval_clearProgram i actual,rfl,WordBound.update S actual hsmall i [] (by simp)⟩
      exact hr.mono (by have hs := hsmall i; omega)) xs r r ⟨rfl,small⟩
  exact hh

end QuartetApprox.TreeWordClearList
