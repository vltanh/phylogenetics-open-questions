module
public import QuartetApprox.TreeWordGlobalProgram
public import QuartetApprox.TreeWordGlobalQuality
public import QuartetApprox.MachineCompilerPolynomial
public import QuartetApprox.MachineExact
@[expose] public section
namespace QuartetApprox
open WordProgram
set_option maxRecDepth 20000
set_option synthInstance.maxSize 60000

/-- The original dense rooted theorem, including a single deterministic
finite-state tape machine for each fixed positive coefficient. Every source
preprocessing, min-cut, candidate construction, score and selection step is
realized by its concrete finite controller and proved polynomial clock. -/
theorem actual_dense_rooted (ε : ℚ) (pos : 0<ε) :
    polyApprox 3 (fun n => max 1 (ε*n)) := by
  classical
  obtain ⟨b,R,C,hb,coefficient,_hC,scale,rounding⟩ := source_parameters ε pos
  have positive : 0<b := by omega
  let B := TreeWordGlobal.backend
  let I := TreeWordGlobal.initialInstaller b positive
  let P := TreeWordGlobal.program b R B I
  letI : Fintype (Control P) := TreeWordGlobal.programFintype b R B I
  let W := TreeWordGlobal.wordCoefficient b R B I
  let D := TreeWordGlobal.wordDegree b R B I
  apply polyApprox_of_eventually 3 (fun n => max 1 (ε*n)) (fun _ => le_max_left _ _) (2*b)
    P.machine (compilerConstant (TreeWordGlobal.registers b R) W) (2*D+2)
  intro n hn _hnPositive data
  have bn : b ≤ n := by omega
  have hp := (TreeWordGlobal.program_runs b R positive B I n
    (TreeWordGlobal.memory b (inputCode 3 n data).length) bn data le_rfl).mono
      (TreeWordGlobal.wholeClock_input_polynomial b R n B I data)
  obtain ⟨out,he,initialTree,_initialValid,code,output⟩ := hp
  obtain ⟨best,valid,word,_count,quality⟩ := TreeWordGlobal.code_quality_max ε pos b R n hb hn
    coefficient C scale rounding data (score 3 n data initialTree:ℚ) out.registers code
  have hrun : P.run (W*((inputCode 3 n data).length+1)^D) (P.initialConfig (inputCode 3 n data))=
      some (outputCode best) := by
    rw [run_eq_eval]
    change ((TreeWordGlobal.program b R B I).eval
      (TreeWordGlobal.wordCoefficient b R B I*((inputCode 3 n data).length+1)^(TreeWordGlobal.wordDegree b R B I))
      ⟨(TreeWordGlobal.program b R B I).start,initialRegisters (inputCode 3 n data)⟩).map
      (fun final => final.registers 0)=some (outputCode best)
    rw [he]
    simp only [Option.map_some,output,word]
  exact ⟨best,valid,WordProgram.executes_poly P (inputCode 3 n data) (outputCode best) W D hrun,quality⟩

end QuartetApprox
