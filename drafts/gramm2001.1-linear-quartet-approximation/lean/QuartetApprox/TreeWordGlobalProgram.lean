module
public import QuartetApprox.TreeWordGlobalFamily
public import QuartetApprox.TreeWordGlobalStartup
public import QuartetApprox.TreeWordGlobalOutput
@[expose] public section
namespace QuartetApprox.TreeWordGlobal
open WordProgram
set_option maxRecDepth 20000
set_option synthInstance.maxSize 60000

noncomputable def program (b R : Nat) (B : Backend) (I : Installer b (initialTemplate b)) :=
  sequence (startupProgram b R B I) (sequence (searchProgram b R B) (outputProgram b R))
noncomputable def wholeClock (b R n S : Nat) (B : Backend) (I : Installer b (initialTemplate b)) :=
  startupClock b R n S B I+(searchClock b R B S+10*(S+1)+1)+1
noncomputable def wholeCoefficient (b R : Nat) (B : Backend) (I : Installer b (initialTemplate b)) :=
  (evaluateCoefficient b (initialTemplate b) 0 B.constant I.constant+100+11*b)+
    ((branches b R).length*(familyCoefficient b R B+1)+1)+20
noncomputable def wholeDegree (b R : Nat) (B : Backend) (I : Installer b (initialTemplate b)) :=
  (B.degree+I.degree+8)+familyDegree b R B+1

/-- An actual finite controller starts on the original input, evaluates
all candidates, and writes the selected original tree code to register zero. -/
theorem program_runs (b R : Nat) (positive : 0<b) (B : Backend) (I : Installer b (initialTemplate b))
    (n S : Nat) (bn : b ≤ n) (data : Profile) (memorySize : memory b (inputCode 3 n data).length ≤ S) :
    (program b R B I).Runs (wholeClock b R n S B I) (initialRegisters (inputCode 3 n data)) (fun final =>
      ∃ initialTree : Tree Nat,onLabels n initialTree ∧
        Code b R (edgeCount b) n data (score 3 n data initialTree:ℚ) (fullHistory b R n []) final ∧
        final 0=final (minimumSlot b R 32)) := by
  obtain ⟨initialized,hi,initialTree,initialValid,initialSmall,initialCode⟩ := startup_runs b R positive B I n S bn data memorySize
  obtain ⟨searched,hs,searchSmall,searchCode⟩ := search_runs b R B n S data initialized.registers initialSmall memorySize _ [] initialCode
  obtain ⟨final,hf,output,finalCode⟩ := output_runs b R (edgeCount b) n S data _ (fullHistory b R n [])
    searched.registers searchSmall searchCode
  have htail := sequence_eval (searchProgram b R B) (outputProgram b R) _ _ _ _ _ hs hf
  have hall := sequence_eval (startupProgram b R B I) (sequence (searchProgram b R B) (outputProgram b R)) _ _ _ _ _ hi htail
  exact ⟨_,hall,initialTree,initialValid,finalCode,output⟩

theorem wholeClock_polynomial (b R n S : Nat) (B : Backend) (I : Installer b (initialTemplate b)) (nS : n ≤ S) :
    wholeClock b R n S B I ≤ wholeCoefficient b R B I*(S+1)^wholeDegree b R B I := by
  let P := (S+1)^wholeDegree b R B I
  have hbase : 1 ≤ S+1 := by omega
  have hs := startupClock_polynomial b R n S B I nS
  have hf := searchClock_polynomial b R B S
  have hsp : (S+1)^(B.degree+I.degree+8) ≤ P := pow_le_pow_right' hbase (by unfold wholeDegree; omega)
  have hfp : (S+1)^familyDegree b R B ≤ P := pow_le_pow_right' hbase (by unfold wholeDegree; omega)
  have hlin : S+1 ≤ P := by simpa only [pow_one] using pow_le_pow_right' hbase (show 1 ≤ wholeDegree b R B I by unfold wholeDegree; omega)
  have hone : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have hsm := Nat.mul_le_mul_left (evaluateCoefficient b (initialTemplate b) 0 B.constant I.constant+100+11*b) hsp
  have hfm := Nat.mul_le_mul_left ((branches b R).length*(familyCoefficient b R B+1)+1) hfp
  unfold wholeClock wholeCoefficient
  change _ ≤ _*P
  nlinarith

noncomputable def wordCoefficient (b R : Nat) (B : Backend) (I : Installer b (initialTemplate b)) :=
  wholeCoefficient b R B I*(1000*(b+1)+1)^wholeDegree b R B I
noncomputable def wordDegree (b R : Nat) (B : Backend) (I : Installer b (initialTemplate b)) := 2*wholeDegree b R B I

theorem wholeClock_input_polynomial (b R n : Nat) (B : Backend) (I : Installer b (initialTemplate b)) (data : Profile) :
    wholeClock b R n (memory b (inputCode 3 n data).length) B I ≤
      wordCoefficient b R B I*((inputCode 3 n data).length+1)^wordDegree b R B I := by
  let L := (inputCode 3 n data).length
  have hn : n ≤ memory b L := (TreeWordCandidate.input_length n data).trans (memory_input b L)
  have hw := wholeClock_polynomial b R n (memory b L) B I hn
  have hone := TreeWordCandidate.square_positive L
  have hb : memory b L+1 ≤ (1000*(b+1)+1)*(L+1)^2 := by unfold memory; nlinarith
  have hp := Nat.pow_le_pow_left hb (wholeDegree b R B I)
  have hm := Nat.mul_le_mul_left (wholeCoefficient b R B I) hp
  calc
    _ ≤ wholeCoefficient b R B I*((1000*(b+1)+1)*(L+1)^2)^wholeDegree b R B I := hw.trans hm
    _ = _ := by rw [mul_pow,← pow_mul]; unfold wordCoefficient wordDegree; ring

@[instance_reducible] noncomputable def programFintype (b R : Nat) (B : Backend) (I : Installer b (initialTemplate b)) :
    Fintype (Control (program b R B I)) := by
  letI := startupProgramFintype b R B I
  letI := searchProgramFintype b R B
  infer_instance

end QuartetApprox.TreeWordGlobal
