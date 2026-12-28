module
public import QuartetApprox.TreeWordGlobalBody
@[expose] public section
namespace QuartetApprox.TreeWordGlobal
open WordProgram
set_option maxRecDepth 16000
set_option synthInstance.maxSize 60000

@[instance_reducible] noncomputable def candidateProgramFintype (b R count : Nat) (countR : count ≤ R)
    (backend installer : Machine) (T : Tree Nat) :
    Fintype (Control (candidateProgram b R count countR backend installer T)) := by
  letI := TreeWordCandidate.programFintype (layout b R) (loop b R) backend installer T
    (editSources b R count countR) (localBuffer b R) (anchorBuffer b R)
  infer_instance

@[instance_reducible] noncomputable def candidateScoreProgramFintype (b R count : Nat) (countR : count ≤ R)
    (backend installer : Machine) (T : Tree Nat) :
    Fintype (Control (candidateScoreProgram b R count countR backend installer T)) := by
  letI := candidateProgramFintype b R count countR backend installer T
  infer_instance

@[instance_reducible] noncomputable def evaluateProgramFintype (b R count : Nat) (countR : count ≤ R)
    (backend installer : Machine) (T : Tree Nat) :
    Fintype (Control (evaluateProgram b R count countR backend installer T)) := by
  letI := candidateProgramFintype b R count countR backend installer T
  infer_instance

@[instance_reducible] noncomputable def bodyProgramFintype (b R count : Nat) (countR : count ≤ R)
    (backend installer : Machine) (T : Tree Nat) :
    Fintype (Control (bodyProgram b R count countR backend installer T)) := by
  letI := evaluateProgramFintype b R count countR backend installer T
  letI := TreeWordGlobalGuard.programFintype (layout b R)
  infer_instance

@[instance_reducible] noncomputable def initialProgramFintype (b R : Nat) (backend installer : Machine) (T : Tree Nat) :
    Fintype (Control (initialProgram b R backend installer T)) := by
  letI := candidateScoreProgramFintype b R 0 (Nat.zero_le R) backend installer T
  infer_instance

end QuartetApprox.TreeWordGlobal
