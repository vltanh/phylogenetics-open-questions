module
public import QuartetApprox.MachineWordSimple
public import QuartetApprox.MachineWordCompare
public import QuartetApprox.MinCutSize
@[expose] public section
namespace QuartetApprox.MinCut.Word
open WordProgram
variable {K : Nat}

/-- Literal unary transfer inside an arbitrary caller register file. -/
def addProgram (slot : Fin 2 → Fin (K+1)) := WordMove.program.mapRegisters slot

def addRegisters (slot : Fin 2 → Fin (K+1)) (a b : Nat) (r : RegisterFile K) :=
  Function.update (Function.update r (slot 0) []) (slot 1) (List.replicate (a+b) true)

theorem eval_add (slot : Fin 2 → Fin (K+1)) (hi : Function.Injective slot)
    (a b : Nat) (r : RegisterFile K)
    (ha : r (slot 0)=List.replicate a true) (hb : r (slot 1)=List.replicate b true) :
    (addProgram slot).eval (2*a+2) ⟨.read,r⟩=some ⟨.halt,addRegisters slot a b r⟩ := by
  have hsmall : (![List.replicate a true,List.replicate b true] : RegisterFile 1)=
      (fun i => r (slot i)) := by
    funext i
    fin_cases i
    · exact ha.symm
    · exact hb.symm
  have hembed : Function.extend slot ![List.replicate a true,List.replicate b true] r=r := by
    rw [hsmall]
    exact extend_registerFile_self slot hi r
  have hv : (![[],List.replicate (a+b) true] : RegisterFile 1)=
      Function.update (Function.update ![List.replicate a true,List.replicate b true]
        0 []) 1 (List.replicate (a+b) true) := by
    funext i
    fin_cases i <;> simp
  have hfinal : Function.extend slot ![[],List.replicate (a+b) true] r=addRegisters slot a b r := by
    rw [hv,← update_extend_registers slot hi,← update_extend_registers slot hi,hembed]
    rfl
  have he := eval_mapRegisters WordMove.program slot hi r (2*a+2)
    ⟨.read,![List.replicate a true,List.replicate b true]⟩
  rw [WordMove.eval_add] at he
  simpa only [WordConfig.mapRegisters,hembed,hfinal,Option.map_some,addProgram] using he

theorem addRegisters_frame (slot : Fin 2 → Fin (K+1)) (a b : Nat) (r : RegisterFile K)
    (j : Fin (K+1)) (hj0 : j≠slot 0) (hj1 : j≠slot 1) :
    addRegisters slot a b r j=r j := by
  simp [addRegisters,Function.update,hj0,hj1]

def moveRegisters (slot : Fin 2 → Fin (K+1)) (word tail : List Bool) (r : RegisterFile K) :=
  Function.update (Function.update r (slot 0) []) (slot 1) (word.reverse++tail)

/-- The same concrete program reverses an arbitrary encoded row or path word. -/
theorem eval_move (slot : Fin 2 → Fin (K+1)) (hi : Function.Injective slot)
    (word tail : List Bool) (r : RegisterFile K) (ha : r (slot 0)=word) (hb : r (slot 1)=tail) :
    (addProgram slot).eval (2*word.length+2) ⟨.read,r⟩=
      some ⟨.halt,moveRegisters slot word tail r⟩ := by
  have hsmall : (![word,tail] : RegisterFile 1)=(fun i => r (slot i)) := by
    funext i
    fin_cases i
    · exact ha.symm
    · exact hb.symm
  have hembed : Function.extend slot ![word,tail] r=r := by
    rw [hsmall]
    exact extend_registerFile_self slot hi r
  have hv : (![[],word.reverse++tail] : RegisterFile 1)=
      Function.update (Function.update ![word,tail] 0 []) 1 (word.reverse++tail) := by
    funext i
    fin_cases i <;> simp
  have hfinal : Function.extend slot ![[],word.reverse++tail] r=moveRegisters slot word tail r := by
    rw [hv,← update_extend_registers slot hi,← update_extend_registers slot hi,hembed]
    rfl
  have he := eval_mapRegisters WordMove.program slot hi r (2*word.length+2) ⟨.read,![word,tail]⟩
  rw [WordMove.eval_move] at he
  simpa only [WordConfig.mapRegisters,hembed,hfinal,Option.map_some,addProgram] using he

end QuartetApprox.MinCut.Word
