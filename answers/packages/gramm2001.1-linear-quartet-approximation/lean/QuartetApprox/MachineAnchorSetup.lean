module
public import QuartetApprox.MachineAnchorStreams
@[expose] public section
namespace QuartetApprox.AnchorInputMachine
open WordProgram

def setupCleared (r : Registers) := Function.update (Function.update (Function.update
  (Function.update (Function.update r 1 []) 3 []) 16 []) 17 []) 18 []

def setupOutput (n : Nat) (data : Profile) (r : Registers) :=
  Function.update (Function.update (setupCleared r) 0 (tagStream ((choose 4 (List.range n)).map data)))
    1 (List.replicate n true)

def setupClock (n : Nat) (r : Registers) :=
  (r 1).length+(r 3).length+(r 16).length+(r 17).length+(r 18).length+2*n+17

theorem setup_eval (n : Nat) (data : Profile) (r : Registers) (hr : r 0=inputCode 4 n data) :
    setup.eval (setupClock n r) ⟨setup.start,r⟩=
      some ⟨.second (.second (.second (.second (.second .halt)))),setupOutput n data r⟩ := by
  let r1 := Function.update r (1 : Fin 20) []
  let r2 := Function.update r1 (3 : Fin 20) []
  let r3 := Function.update r2 (16 : Fin 20) []
  let r4 := Function.update r3 (17 : Fin 20) []
  let r5 := Function.update r4 (18 : Fin 20) []
  have h1 := eval_clearProgram (1 : Fin 20) r
  have h3 : (clearProgram (3 : Fin 20)).eval ((r 3).length+2) ⟨false,r1⟩=some ⟨true,r2⟩ := by
    simpa [r1] using eval_clearProgram (3 : Fin 20) r1
  have h16 : (clearProgram (16 : Fin 20)).eval ((r 16).length+2) ⟨false,r2⟩=some ⟨true,r3⟩ := by
    simpa [r2,r1] using eval_clearProgram (16 : Fin 20) r2
  have h17 : (clearProgram (17 : Fin 20)).eval ((r 17).length+2) ⟨false,r3⟩=some ⟨true,r4⟩ := by
    simpa [r3,r2,r1] using eval_clearProgram (17 : Fin 20) r3
  have h18 : (clearProgram (18 : Fin 20)).eval ((r 18).length+2) ⟨false,r4⟩=some ⟨true,r5⟩ := by
    simpa [r4,r3,r2,r1] using eval_clearProgram (18 : Fin 20) r4
  let slot : Fin 2 → Fin 20 := ![0,1]
  have hi : Function.Injective slot := by decide
  have h50 : r5 0=inputCode 4 n data := by simpa [r5,r4,r3,r2,r1] using hr
  have h51 : r5 1=[] := by simp [r5,r4,r3,r2,r1]
  have hsmall : (![inputCode 4 n data,[]] : RegisterFile 1)=(fun i => r5 (slot i)) := by
    funext i
    fin_cases i
    · exact h50.symm
    · exact h51.symm
  have hembed : Function.extend slot ![inputCode 4 n data,[]] r5=r5 := by
    rw [hsmall]
    exact extend_registerFile_self slot hi r5
  have hv : (![tagStream ((choose 4 (List.range n)).map data),List.replicate n true] : RegisterFile 1)=
      Function.update (Function.update ![inputCode 4 n data,[]] 0 (tagStream ((choose 4 (List.range n)).map data)))
        1 (List.replicate n true) := by
    funext i
    fin_cases i <;> simp
  have hfinal : Function.extend slot ![tagStream ((choose 4 (List.range n)).map data),List.replicate n true] r5=
      setupOutput n data r := by
    rw [hv,← update_extend_registers slot hi,← update_extend_registers slot hi,hembed]
    rfl
  have hheader := eval_mapRegisters UnaryHead.program slot hi r5 (2*n+2) ⟨.read,![inputCode 4 n data,[]]⟩
  rw [UnaryHead.eval_inputCode] at hheader
  have hh : headerParser.eval (2*n+2) ⟨.read,r5⟩=some ⟨.halt,setupOutput n data r⟩ := by
    simpa only [WordConfig.mapRegisters,hembed,hfinal,Option.map_some,headerParser] using hheader
  have hlast := sequence_eval (clearProgram (18 : Fin 20)) headerParser _ _ _ _ _ h18 hh
  have hfourth := sequence_eval (clearProgram (17 : Fin 20)) (sequence (clearProgram (18 : Fin 20)) headerParser)
    _ _ _ _ _ h17 hlast
  have hthird := sequence_eval (clearProgram (16 : Fin 20))
    (sequence (clearProgram (17 : Fin 20)) (sequence (clearProgram (18 : Fin 20)) headerParser))
    _ _ _ _ _ h16 hfourth
  have hsecond := sequence_eval (clearProgram (3 : Fin 20))
    (sequence (clearProgram (16 : Fin 20))
      (sequence (clearProgram (17 : Fin 20)) (sequence (clearProgram (18 : Fin 20)) headerParser)))
    _ _ _ _ _ h3 hthird
  have hfirst := sequence_eval (clearProgram (1 : Fin 20))
    (sequence (clearProgram (3 : Fin 20)) (sequence (clearProgram (16 : Fin 20))
      (sequence (clearProgram (17 : Fin 20)) (sequence (clearProgram (18 : Fin 20)) headerParser))))
    _ _ _ _ _ h1 hsecond
  convert hfirst using 1 <;> congr 1 <;> dsimp only [setupClock] <;> omega

theorem setupOutput_small (n : Nat) (data : Profile) (r : Registers) (h : Small n r) :
    Small n (setupOutput n data r) := by
  have hc : Small n (setupCleared r) :=
    Small.update n _ (Small.update n _ (Small.update n _ (Small.update n _
      (Small.update n r h 1 [] (by simp)) 3 [] (by simp)) 16 [] (by simp)) 17 [] (by simp)) 18 [] (by simp)
  have hs : Small n (Function.update (setupCleared r) 0 (tagStream ((choose 4 (List.range n)).map data))) := by
    intro i h0 h3
    simpa only [Function.update_of_ne h0] using hc i h0 h3
  exact Small.update n _ hs 1 (List.replicate n true) (by simp)

theorem setup_runs (n : Nat) (data : Profile) (r : Registers) (hr : r 0=inputCode 4 n data)
    (h : Small n r) (hacc : (r 3).length≤n) :
    setup.Runs (20*(n+1)) r (fun final => final 0=tagStream ((choose 4 (List.range n)).map data) ∧
      final 1=List.replicate n true ∧ final 2=r 2 ∧ final 3=[] ∧ Small n final) := by
  have hh : setup.Runs (setupClock n r) r (fun final => final 0=tagStream ((choose 4 (List.range n)).map data) ∧
      final 1=List.replicate n true ∧ final 2=r 2 ∧ final 3=[] ∧ Small n final) := by
    refine ⟨_,setup_eval n data r hr,?_,?_,?_,?_,setupOutput_small n data r h⟩ <;>
      simp [setupOutput,setupCleared]
  apply hh.mono
  have h1 := h 1 (by decide) (by decide)
  have h16 := h 16 (by decide) (by decide)
  have h17 := h 17 (by decide) (by decide)
  have h18 := h 18 (by decide) (by decide)
  dsimp only [setupClock]
  omega

end QuartetApprox.AnchorInputMachine
