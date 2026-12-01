module
public import QuartetApprox.TreeWordGlobalCandidate
@[expose] public section
namespace QuartetApprox.TreeWordGlobal
open WordProgram TreeWordClasses TreeWordLocalCollection
open TreeWordRelabel (unary)
set_option maxRecDepth 16000
set_option synthInstance.maxSize 60000

def candidateScoreProgram (b R count : Nat) (countR : count ≤ R) (backend installer : Machine) (T : Tree Nat) :=
  sequence (candidateProgram b R count countR backend installer T)
    (TreeWordRootedScoreCall.program (slot b R) (layout b R).profile)
def candidateScoreClock (b R count n CB dB CI dI S : Nat) (T : Tree Nat) :=
  candidateClock b R count n CB dB CI dI S T+TreeWordRootedScoreCall.clock S+1

theorem candidate_score_runs (b R count : Nat) (countR : count ≤ R)
    (backend installer : Machine) (CB dB CI dI : Nat) (backendSpec : TreeWordLocalBackend.Spec backend CB dB)
    (T : Tree Nat) (valid : onLabels b T) (installerSpec : TreeWordInstallerCall.Spec b T installer CI dI)
    (edits : List (Nat×Nat)) (bounded : ∀ edit∈edits,edit.2<(edgeNames T).length)
    (n S : Nat) (anchors : Fin b → Nat) (ordered : StrictMono anchors) (hn : ∀ i,anchors i<n) (data : Profile)
    (r : RegisterFile (registers b R)) (small : WordBound S r)
    (input : r (layout b R).profile=inputCode 3 n data)
    (anchorWords : ∀ i,r ((layout b R).anchor i)=unary (anchors i))
    (one : r (layout b R).one=unary 1) (two : r (layout b R).two=unary 2)
    (editWords : TreeWordCorrection.SourceWords (editSources b R count countR) edits r)
    (boundWord : r (loop b R 0)=unary n)
    (memorySize : TreeWordCandidate.memory b T (inputCode 3 n data).length ≤ S) :
    let B := TreeWordTemplate.rename (TreeWordTemplate.anchorLabel anchors) T
    let extra := TreeWordClassData.extra n anchors T
    let loc := TreeWordClassData.placement anchors T (indexFunction anchors T data edits bounded)
    (candidateScoreProgram b R count countR backend installer T).Runs (candidateScoreClock b R count n CB dB CI dI S T) r
      (fun final => ∃ N : Fin (edgeNames T).length → Tree Nat,
        (∀ i,GoodLocal B extra loc (completeRequests n data) (actualEdge anchors T i) (N i)) ∧
        final (slot b R 15)=outputCode (TreeWordInstallerCall.result T anchors (localFamily anchors T N)) ∧
        final (slot b R 20)=unary (score 3 n data (TreeWordInstallerCall.result T anchors (localFamily anchors T N))) ∧
        onLabels n (TreeWordInstallerCall.result T anchors (localFamily anchors T N)) ∧ WordBound S final ∧
        TreeWordCandidate.Frame (layout b R) (loop b R) (localBuffer b R) (anchorBuffer b R) final r) := by
  obtain ⟨built,hbuild,N,hgood,hcode,hvalid,hbuildSmall,hbuildFrame⟩ := candidate_runs b R count countR
    backend installer CB dB CI dI backendSpec T valid installerSpec edits bounded n S anchors ordered hn data r small
      input anchorWords one two editWords boundWord memorySize
  let candidate := TreeWordInstallerCall.result T anchors (localFamily anchors T N)
  have profileFrame : built.registers (layout b R).profile=r (layout b R).profile := hbuildFrame _
    (loopProtected_core (layout_valid b R) (loop_valid b R) 0 (by decide) (by decide) (by decide) (by decide))
    (buffer_outside_saved b R (localBuffer b R) (by change 54 ≤ 54 ∧ 54 ≤ 55; decide) (.inl 0)).symm
    (buffer_outside_saved b R (anchorBuffer b R) (by change 54 ≤ 55 ∧ 55 ≤ 55; decide) (.inl 0)).symm
  have nS : n ≤ S := by
    have h := (TreeWordCandidate.memory_classes b T n _ (TreeWordCandidate.input_length n data)).trans memorySize
    omega
  obtain ⟨scored,hscore,htree,hcount,hscoreSmall,hscoreFrame⟩ := TreeWordRootedScoreCall.score_runs (slot b R)
    (slot_injective b R) (layout b R).profile ((layout_valid b R).core_outside 0) n S data candidate hvalid
      built.registers hbuildSmall hcode (profileFrame.trans input) nS
  have hall := sequence_eval (candidateProgram b R count countR backend installer T)
    (TreeWordRootedScoreCall.program (slot b R) (layout b R).profile) _ _ _ _ _ hbuild hscore
  refine ⟨_,hall,N,hgood,htree,hcount,hvalid,hscoreSmall,?_⟩
  intro j hj hl ha
  change scored.registers j=r j
  rw [hscoreFrame j (by rintro ⟨i,he⟩; exact hj.1.2.2 i he.symm)]
  exact hbuildFrame j hj hl ha

end QuartetApprox.TreeWordGlobal
