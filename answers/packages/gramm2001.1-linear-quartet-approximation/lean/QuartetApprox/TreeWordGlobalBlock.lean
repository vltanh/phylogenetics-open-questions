module
public import QuartetApprox.TreeWordGlobalFinite
@[expose] public section
namespace QuartetApprox.TreeWordGlobal
open WordProgram TreeWordClasses TreeWordEnumerate
set_option maxRecDepth 16000
set_option synthInstance.maxSize 60000

def evaluateCoefficient (b : Nat) (T : Tree Nat) (count CB CI : Nat) :=
  TreeWordCandidate.coefficient b T count CB CI+4000
def bodyCoefficient (b : Nat) (T : Tree Nat) (count CB CI : Nat) :=
  TreeWordCandidate.coefficient b T count CB CI+100*b+6000

theorem evaluateClock_polynomial (b R count n CB dB CI dI S : Nat) (T : Tree Nat) (hn : n ≤ S) :
    evaluateClock b R count n CB dB CI dI S T ≤ evaluateCoefficient b T count CB CI*(S+1)^(dB+dI+8) := by
  let P := (S+1)^(dB+dI+8)
  have base : 1 ≤ S+1 := by omega
  have hlin : S+1 ≤ P := by simpa only [pow_one,P] using pow_le_pow_right' base (show 1 ≤ dB+dI+8 by omega)
  have hone : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have hscore : (S+1)^6 ≤ P := pow_le_pow_right' base (by omega)
  have h3000 := Nat.mul_le_mul_left 3000 hscore
  have h100 := Nat.mul_le_mul_left 100 hlin
  have hc := TreeWordCandidate.clock_polynomial b T count n CB dB CI dI S hn
  change TreeWordCandidate.clock b T count n CB dB CI dI S ≤ TreeWordCandidate.coefficient b T count CB CI*P at hc
  unfold evaluateClock candidateClock TreeWordRootedScoreCall.clock TreeWordMinimum.clock evaluateCoefficient
  change _ ≤ (TreeWordCandidate.coefficient b T count CB CI+4000)*P
  nlinarith

theorem bodyClock_polynomial (b R count n CB dB CI dI S : Nat) (T : Tree Nat) (hn : n ≤ S) :
    bodyClock b R count n CB dB CI dI S T ≤ bodyCoefficient b T count CB CI*(S+1)^(dB+dI+8) := by
  have base : 1 ≤ S+1 := by omega
  have hlin : S+1 ≤ (S+1)^(dB+dI+8) := by simpa only [pow_one] using pow_le_pow_right' base (show 1 ≤ dB+dI+8 by omega)
  have hone : 1 ≤ (S+1)^(dB+dI+8) := Nat.one_le_pow _ _ (by omega)
  have hguard := Nat.mul_le_mul_left (30*b+1) hlin
  have he := evaluateClock_polynomial b R count n CB dB CI dI S T hn
  unfold bodyClock TreeWordGlobalGuard.clock bodyCoefficient evaluateCoefficient at *
  nlinarith

theorem initialClock_polynomial (b R n CB dB CI dI S : Nat) (T : Tree Nat) (hn : n ≤ S) :
    initialClock b R n CB dB CI dI S T ≤ evaluateCoefficient b T 0 CB CI*(S+1)^(dB+dI+8) := by
  have base : 1 ≤ S+1 := by omega
  have hlin : S+1 ≤ (S+1)^(dB+dI+8) := by simpa only [pow_one] using pow_le_pow_right' base (show 1 ≤ dB+dI+8 by omega)
  have hone : 1 ≤ (S+1)^(dB+dI+8) := Nat.one_le_pow _ _ (by omega)
  have hscore : (S+1)^6 ≤ (S+1)^(dB+dI+8) := pow_le_pow_right' base (by omega)
  have h3000 := Nat.mul_le_mul_left 3000 hscore
  have hc := TreeWordCandidate.clock_polynomial b T 0 n CB dB CI dI S hn
  unfold initialClock candidateScoreClock candidateClock TreeWordRootedScoreCall.clock evaluateCoefficient
  nlinarith

def blockProgram (b R count : Nat) (countR : count ≤ R) (backend installer : Machine) (T : Tree Nat) :=
  TreeWordEnumerate.program (bodyProgram b R count countR backend installer T) (Loops.layers b R count countR)
def blockClock (b R count CB dB CI dI S : Nat) (T : Tree Nat) :=
  (bodyCoefficient b T count CB CI+31*(b+2*count))*(S+1)^(dB+dI+8+(b+2*count))

/-- Instantiate every literal mixed-bound nested loop with the complete
guarded candidate/minimum body, preserving the actual best-tree code. -/
theorem block_runs (b R count : Nat) (countR : count ≤ R)
    (backend installer : Machine) (CB dB CI dI : Nat) (backendSpec : TreeWordLocalBackend.Spec backend CB dB)
    (T : Tree Nat) (valid : onLabels b T) (installerSpec : TreeWordInstallerCall.Spec b T installer CI dI)
    (n S : Nat) (data : Profile) (r : RegisterFile (registers b R)) (small : WordBound S r)
    (memorySize : memory b (inputCode 3 n data).length ≤ S)
    (baseline : ℚ) (visited : List Token) (code : Code b R (edgeCount b) n data baseline visited r) :
    (blockProgram b R count countR backend installer T).Runs (blockClock b R count CB dB CI dI S T) r (fun final =>
      WordBound S final ∧ Code b R (edgeCount b) n data baseline
        (TreeWordEnumerate.fold (fun tuple history => ⟨T,count,tuple⟩::history) (Loops.bounds b count n (edgeCount b)) visited) final) := by
  have hnS : n ≤ S := (TreeWordCandidate.input_length n data).trans ((memory_input b _).trans memorySize)
  have hb := Loops.bounds_ready b R count n (edgeCount b) countR r code.1.bound code.1.edges
  have he := TreeWordEnumerate.runs_polynomial (bodyProgram b R count countR backend installer T)
    (Loops.layers b R count countR) (Loops.bodyWrites b R) (Loops.wellFormed b R count countR)
    (Loops.bounds b count n (edgeCount b)) S (bodyCoefficient b T count CB CI) (dB+dI+8)
    (fun tuple history => (⟨T,count,tuple⟩ : Token)::history) visited
    (Code b R (edgeCount b) n data baseline)
    (by intro state f j word hj hf; exact hf.update_work count countR f j word hj)
    r hb small code (by
      intro tuple bounded state f bounds indices bound hf
      exact (body_runs b R count countR backend installer CB dB CI dI backendSpec T valid installerSpec
        n S data tuple bounded f bound indices memorySize baseline state hf).mono
          (bodyClock_polynomial b R count n CB dB CI dI S T hnS))
  have hp := he.post (next := fun final => WordBound S final ∧ Code b R (edgeCount b) n data baseline
    (TreeWordEnumerate.fold (fun tuple history => (⟨T,count,tuple⟩ : Token)::history) (Loops.bounds b count n (edgeCount b)) visited) final)
    (by intro _ h; exact ⟨h.2.1,h.2.2⟩)
  simpa only [blockProgram,blockClock,Loops.layers_length] using hp

@[instance_reducible] noncomputable def blockProgramFintype (b R count : Nat) (countR : count ≤ R)
    (backend installer : Machine) (T : Tree Nat) :
    Fintype (Control (blockProgram b R count countR backend installer T)) := by
  letI := bodyProgramFintype b R count countR backend installer T
  exact TreeWordEnumerate.programFintype _ _

end QuartetApprox.TreeWordGlobal
