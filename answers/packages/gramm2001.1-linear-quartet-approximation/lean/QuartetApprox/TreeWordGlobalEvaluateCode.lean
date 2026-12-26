module
public import QuartetApprox.TreeWordGlobalCode
@[expose] public section
namespace QuartetApprox.TreeWordGlobal
open WordProgram TreeWordClasses TreeWordLocalCollection TreeWordEnumerate
set_option maxRecDepth 16000
set_option synthInstance.maxSize 60000

theorem evaluate_code_runs (b R count : Nat) (countR : count ≤ R)
    (backend installer : Machine) (CB dB CI dI : Nat) (backendSpec : TreeWordLocalBackend.Spec backend CB dB)
    (T : Tree Nat) (valid : onLabels b T) (installerSpec : TreeWordInstallerCall.Spec b T installer CI dI)
    (n S : Nat) (data : Profile) (tuple : List Nat) (bounded : Bounded tuple (Loops.bounds b count n (edgeCount b)))
    (ordered : StrictMono (Loops.tupleAnchors b tuple))
    (r : RegisterFile (registers b R)) (small : WordBound S r)
    (indices : Indices (Loops.layers b R count countR) tuple r)
    (memorySize : memory b (inputCode 3 n data).length ≤ S)
    (baseline : ℚ) (visited : List Token) (code : Code b R (edgeCount b) n data baseline visited r) :
    (evaluateProgram b R count countR backend installer T).Runs (evaluateClock b R count n CB dB CI dI S T) r
      (fun final => StreamFrame (Loops.bodyWrites b R) final r ∧ WordBound S final ∧
        Code b R (edgeCount b) n data baseline (⟨T,count,tuple⟩::visited) final) := by
  obtain ⟨env,best,bestValid,bestWord,bestScore,bestBound,oldCertified⟩ := code
  obtain ⟨length,anchorBound,anchorWords,editLength,editBounds,editWords⟩ :=
    Loops.decode b R count countR n (edgeCount b) tuple r bounded indices
  have editsBounded : ∀ edit∈Loops.tupleEdits b count tuple,edit.2<(edgeNames T).length := by
    intro edit he
    rw [template_edges b T valid]
    exact (editBounds edit he).2
  obtain ⟨final,he,N,hgood,next,nextValid,nextWord,nextScore,leBest,leCandidate,hsmall,hframe⟩ := evaluate_runs b R count countR
    backend installer CB dB CI dI backendSpec T valid installerSpec (Loops.tupleEdits b count tuple) editsBounded
      n S (Loops.tupleAnchors b tuple) ordered anchorBound data r small env.profile anchorWords env.one env.two editWords
      env.bound ((template_memory b T valid _).trans memorySize) best bestValid bestWord bestScore
  have frame := hframe.to_frame
  have nonincrease : (score 3 n data next:ℚ) ≤ score 3 n data best := by exact_mod_cast leBest
  have candidateBound : (score 3 n data next:ℚ) ≤ score 3 n data
      (TreeWordInstallerCall.result T (Loops.tupleAnchors b tuple)
        (localFamily (Loops.tupleAnchors b tuple) T N)) := by exact_mod_cast leCandidate
  refine ⟨final,he,frame,hsmall,env.frame frame,next,nextValid,nextWord,nextScore,nonincrease.trans bestBound,?_⟩
  intro token ht q hcert
  rcases List.mem_cons.mp ht with heq | hm
  · subst token
    obtain ⟨_,certificateBounded,certificate⟩ := hcert
    exact candidateBound.trans (certificate N hgood)
  · exact nonincrease.trans (oldCertified token hm q hcert)

end QuartetApprox.TreeWordGlobal
