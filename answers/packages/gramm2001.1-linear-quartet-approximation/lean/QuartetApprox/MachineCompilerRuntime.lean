module
public import QuartetApprox.MachineCompilerSimulation
@[expose] public section
namespace QuartetApprox.WordProgram
variable {K : Nat} {Q : Type}

/-- A quadratic overhead bound in word steps and the initial tape length. -/
def compileClock (fuel tapeSize : Nat) : Nat := (fuel+1)*8*(tapeSize+fuel+2)

theorem compileClock_pos (fuel tapeSize : Nat) : 0 < compileClock fuel tapeSize := by
  dsimp [compileClock]
  positivity

theorem step_none (P : WordProgram K Q) (c : WordConfig K Q) (h : P.step c=none) :
    P.code c.state=.halt := by
  cases hc : P.code c.state with
  | halt => rfl
  | push i b q => simp [step,hc] at h
  | pop i empty zero one => cases hr : c.registers i <;> simp [step,hc,hr] at h

/-- Every halting register program is simulated by its concrete fixed-alphabet
control. Each primitive instruction is justified by actual scanning/shifting
transitions; the only clock growth is the proved tape-length overhead. -/
theorem simulate (P : WordProgram K Q) (fuel : Nat) (c : WordConfig K Q)
    (out : List Bool) (h : P.run fuel c=some out) :
    P.tapeControl.run (compileClock fuel (registerFileTape c.registers).length)
      (tapeCfg c.state c.registers)=some out := by
  induction fuel generalizing c with
  | zero => simp [run] at h
  | succ fuel ih =>
    cases hs : P.step c with
    | none =>
      have hc := step_none P c hs
      have hout : c.registers 0=out := by simpa only [run,hs,Option.some.injEq] using h
      have hh := halt_run P c.state c.registers hc
        (compileClock (fuel+1) (registerFileTape c.registers).length-1)
      have hpos : 1 ≤ compileClock (fuel+1) (registerFileTape c.registers).length :=
        compileClock_pos _ _
      simpa only [Nat.sub_add_cancel hpos,hout] using hh
    | some next =>
      have hh : P.run fuel next=some out := by simpa only [run,hs] using h
      have hi := ih next hh
      obtain ⟨cost,hcost,htrace⟩ := step_run P c next hs
      have he := (htrace (compileClock fuel (registerFileTape next.registers).length)).trans hi
      have hm := size_step P c next hs
      have hlen : (registerFileTape next.registers).length ≤ (registerFileTape c.registers).length+1 := by
        simp only [registerFileTape_length]
        omega
      have hsize : (registerFileTape next.registers).length+fuel+2 ≤
          (registerFileTape c.registers).length+fuel+3 := by omega
      have hc := Nat.mul_le_mul_left ((fuel+1)*8) hsize
      have hbound : cost+compileClock fuel (registerFileTape next.registers).length ≤
          compileClock (fuel+1) (registerFileTape c.registers).length := by
        calc
          _ ≤ 8*((registerFileTape c.registers).length+fuel+3)+
              (fuel+1)*8*((registerFileTape c.registers).length+fuel+3) :=
            Nat.add_le_add (by omega) hc
          _ = _ := by dsimp [compileClock]; ring
      have hp := FiniteControl.run_add_fuel P.tapeControl
        (cost+compileClock fuel (registerFileTape next.registers).length)
        (compileClock (fuel+1) (registerFileTape c.registers).length-
          (cost+compileClock fuel (registerFileTape next.registers).length))
        (tapeCfg c.state c.registers) out he
      simpa only [Nat.add_sub_of_le hbound] using hp

end QuartetApprox.WordProgram
