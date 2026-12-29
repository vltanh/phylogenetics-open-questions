module
public import QuartetApprox.MachineWordCallDefs
@[expose] public section
namespace QuartetApprox

@[simp] theorem update_vector4_0 (a b c d x : List Bool) :
    Function.update ![a,b,c,d] (0 : Fin 4) x=![x,b,c,d] := by
  funext i
  fin_cases i <;> simp

@[simp] theorem update_vector4_1 (a b c d x : List Bool) :
    Function.update ![a,b,c,d] (1 : Fin 4) x=![a,x,c,d] := by
  funext i
  fin_cases i <;> simp

@[simp] theorem update_vector4_2 (a b c d x : List Bool) :
    Function.update ![a,b,c,d] (2 : Fin 4) x=![a,b,x,d] := by
  funext i
  fin_cases i <;> simp

@[simp] theorem update_vector4_3 (a b c d x : List Bool) :
    Function.update ![a,b,c,d] (3 : Fin 4) x=![a,b,c,x] := by
  funext i
  fin_cases i <;> simp

namespace MachineCall
open WordProgram

/-- A single original-machine move is simulated by at most four actual
word-register instructions, without inspecting any unbounded configuration
in the finite controller. -/
theorem transition_eval (M : Machine) (q next : Fin (M.states+1))
    (here written : Symbol) (dir : Bool) (left right : List Symbol)
    (ht : M.transition q here=some (next,written,dir)) :
    ∃ cost : Nat, 0 < cost ∧ cost ≤ 4 ∧ ∀ fuel,
      (program M).eval (cost+fuel) ⟨.step q here,registers left right⟩=
      (program M).eval fuel
        (if dir then ⟨.step next (right.headD .blank),registers (written::left) right.tail⟩
        else ⟨.step next (left.headD .blank),registers left.tail (written::right)⟩) := by
  cases dir with
  | false =>
    cases left with
    | nil =>
      refine ⟨3,by omega,by omega,?_⟩
      intro fuel
      rw [Nat.add_comm 3 fuel]
      cases written with
      | blank => simp [eval,step,program,ht,registers,writeRegister,readRegister]
      | bit b => cases b <;> simp [eval,step,program,ht,registers,writeRegister,readRegister]
    | cons s ss =>
      refine ⟨4,by omega,by omega,?_⟩
      intro fuel
      rw [Nat.add_comm 4 fuel]
      cases s with
      | blank => simp [eval,step,program,ht,registers,writeRegister,readRegister,symbolFirst,symbolSecond,decodeSymbol]
      | bit b => cases b <;> simp [eval,step,program,ht,registers,writeRegister,readRegister,symbolFirst,symbolSecond,decodeSymbol]
  | true =>
    cases right with
    | nil =>
      refine ⟨3,by omega,by omega,?_⟩
      intro fuel
      rw [Nat.add_comm 3 fuel]
      cases written with
      | blank => simp [eval,step,program,ht,registers,writeRegister,readRegister]
      | bit b => cases b <;> simp [eval,step,program,ht,registers,writeRegister,readRegister]
    | cons s ss =>
      refine ⟨4,by omega,by omega,?_⟩
      intro fuel
      rw [Nat.add_comm 4 fuel]
      cases s with
      | blank => simp [eval,step,program,ht,registers,writeRegister,readRegister,symbolFirst,symbolSecond,decodeSymbol]
      | bit b => cases b <;> simp [eval,step,program,ht,registers,writeRegister,readRegister,symbolFirst,symbolSecond,decodeSymbol]

end MachineCall
end QuartetApprox
