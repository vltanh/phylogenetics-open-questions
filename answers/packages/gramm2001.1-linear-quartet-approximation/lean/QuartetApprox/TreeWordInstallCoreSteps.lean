module
public import QuartetApprox.TreeWordInstallCoreDefs
@[expose] public section
namespace QuartetApprox.TreeWordInstall.Core
open WordProgram

def positiveResult (x : Nat) (tail acc : List Bool) (r : RegisterFile 4) :=
  advance tail (false::(List.replicate x true++acc)) r

theorem fork_prefix (l r : Tree Nat) (tail acc : List Bool) (file : RegisterFile 4)
    (input : file 0=outputCode (.fork l r)++tail) (output : file 2=acc) (future : Nat) :
    program.eval (future+2) ⟨.outer,file⟩=
      program.eval future ⟨.outer,advance (outputCode l++outputCode r++tail) (false::acc) file⟩ := by
  simp [eval,step,program,input,output,outputCode,List.append_assoc,advance]

theorem marker_prefix (tail : List Bool) (r : RegisterFile 4) (input : r 0=outputCode (.tip 0)++tail) (future : Nat) :
    program.eval (future+2) ⟨.outer,r⟩=
      program.eval future ⟨.marker Marker.program.start,Function.update r (0 : Fin 5) tail⟩ := by
  simp [eval,step,program,input,outputCode,Function.update_idem]

theorem positive_prefix (x : Nat) (tail acc : List Bool) (r : RegisterFile 4)
    (input : r 0=outputCode (.tip (x+1))++tail) (output : r 2=acc) (future : Nat) :
    program.eval (future+3) ⟨.outer,r⟩=
      program.eval future ⟨.positiveRead,advance (List.replicate x true++false::tail) (true::acc) r⟩ := by
  simp [eval,step,program,input,output,outputCode,List.replicate_succ,List.append_assoc,advance]

set_option maxHeartbeats 3000000 in
theorem positive_walk (x : Nat) (tail acc : List Bool) (r : RegisterFile 4)
    (input : r 0=List.replicate x true++false::tail) (output : r 2=acc) (future : Nat) :
    program.eval (2*x+2+future) ⟨.positiveRead,r⟩=
      program.eval future ⟨.outer,positiveResult x tail acc r⟩ := by
  induction x generalizing acc r with
  | zero =>
    rw [show 2*0+2+future=future+2 by omega]
    simp [eval,step,program,input,output,positiveResult,advance]
  | succ x ih =>
    let next := advance (List.replicate x true++false::tail) (true::acc) r
    have nextInput : next 0=List.replicate x true++false::tail := by simp [next,advance]
    have nextOutput : next 2=true::acc := by simp [next,advance]
    have enter : ∀ budget,program.eval (budget+2) ⟨.positiveRead,r⟩=
        program.eval budget ⟨.positiveRead,next⟩ := by
      intro budget
      simp [eval,step,program,input,output,List.replicate_succ,next,advance]
    have middle := ih (true::acc) next nextInput nextOutput
    have listEq : List.replicate x true++true::acc=List.replicate (x+1) true++acc := by
      simp [List.replicate_add,List.append_assoc]
    have registers : positiveResult x tail (true::acc) next=positiveResult (x+1) tail acc r := by
      funext i
      fin_cases i <;> simp [positiveResult,next,advance,Function.update,listEq]
    rw [show 2*(x+1)+2+future=(2*x+2+future)+2 by omega,enter,middle,registers]

end QuartetApprox.TreeWordInstall.Core
