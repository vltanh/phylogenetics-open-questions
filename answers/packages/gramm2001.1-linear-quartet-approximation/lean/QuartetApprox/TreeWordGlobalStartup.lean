module
public import QuartetApprox.TreeWordGlobalBlock
public import QuartetApprox.TreeWordGlobalTemplates
@[expose] public section
namespace QuartetApprox.TreeWordGlobal
open WordProgram
set_option maxRecDepth 16000
set_option synthInstance.maxSize 60000

def initialTemplate (b : Nat) := machineChain (b-1)
theorem initialTemplate_valid (b : Nat) (positive : 0<b) : onLabels b (initialTemplate b) := machineChain_valid b positive
noncomputable def initialInstaller (b : Nat) (positive : 0<b) : Installer b (initialTemplate b) :=
  Classical.choice (installer_exists b _ (initialTemplate_valid b positive))

def setupProgram (b R : Nat) := TreeWordRootedSetup.program (layout b R) (loop b R) (edgeBound b R) (edgeCount b)
noncomputable def startupProgram (b R : Nat) (B : Backend) (I : Installer b (initialTemplate b)) :=
  sequence (setupProgram b R) (initialProgram b R B.machine I.machine (initialTemplate b))
noncomputable def startupClock (b R n S : Nat) (B : Backend) (I : Installer b (initialTemplate b)) :=
  TreeWordRootedSetup.clock b S+initialClock b R n B.constant B.degree I.constant I.degree S (initialTemplate b)+1

/-- Start from the literal original input, seed a concrete valid
candidate, and initialize the exact best-tree score and source metadata. -/
theorem startup_runs (b R : Nat) (positive : 0<b) (B : Backend) (I : Installer b (initialTemplate b))
    (n S : Nat) (bn : b ≤ n) (data : Profile) (memorySize : memory b (inputCode 3 n data).length ≤ S) :
    (startupProgram b R B I).Runs (startupClock b R n S B I) (initialRegisters (inputCode 3 n data)) (fun final =>
      ∃ initialTree : Tree Nat,onLabels n initialTree ∧ WordBound S final ∧
        Code b R (edgeCount b) n data (score 3 n data initialTree:ℚ) [] final) := by
  have hi := (memory_input b _).trans memorySize
  have he := (memory_edgeCount b _).trans memorySize
  have ht := (memory_two b _).trans memorySize
  obtain ⟨setup,hsetup,ready,small,frame⟩ := TreeWordRootedSetup.runs_initial (layout b R) (layout_valid b R)
    (loop b R) (loop_valid b R) (by rfl) (edgeBound b R) (edge_bound_safe b R) (edgeCount b) n S data bn hi he ht
  obtain ⟨final,hfinal,best,valid,word,count,bound,saved⟩ := initial_runs b R B.machine I.machine
    B.constant B.degree I.constant I.degree B.correct (initialTemplate b) (initialTemplate_valid b positive) I.correct
    n S bn data setup.registers small ready.profile ready.anchors ready.one ready.two ready.bound
    ((template_memory b _ (initialTemplate_valid b positive) _).trans memorySize)
  have hh := sequence_eval (setupProgram b R) (initialProgram b R B.machine I.machine (initialTemplate b))
    _ _ _ _ _ hsetup hfinal
  refine ⟨_,hh,best,valid,bound,?_,best,valid,word,count,le_rfl,?_⟩
  · exact (Env.of_ready ready).frame saved.to_frame
  · intro token mem
    cases mem

theorem startupClock_polynomial (b R n S : Nat) (B : Backend) (I : Installer b (initialTemplate b)) (nS : n ≤ S) :
    startupClock b R n S B I ≤
      (evaluateCoefficient b (initialTemplate b) 0 B.constant I.constant+100+11*b)*(S+1)^(B.degree+I.degree+8) := by
  have he := initialClock_polynomial b R n B.constant B.degree I.constant I.degree S (initialTemplate b) nS
  have hlin : S+1 ≤ (S+1)^(B.degree+I.degree+8) := by
    simpa only [pow_one] using pow_le_pow_right' (by omega : 1 ≤ S+1) (show 1 ≤ B.degree+I.degree+8 by omega)
  have hone : 1 ≤ (S+1)^(B.degree+I.degree+8) := Nat.one_le_pow _ _ (by omega)
  have hl := Nat.mul_le_mul_left (80+11*b) hlin
  unfold startupClock TreeWordRootedSetup.clock
  nlinarith

@[instance_reducible] noncomputable def startupProgramFintype (b R : Nat) (B : Backend) (I : Installer b (initialTemplate b)) :
    Fintype (Control (startupProgram b R B I)) := by
  letI := TreeWordRootedSetup.programFintype (layout b R) (loop b R) (edgeBound b R) (edgeCount b)
  letI := initialProgramFintype b R B.machine I.machine (initialTemplate b)
  infer_instance

end QuartetApprox.TreeWordGlobal
