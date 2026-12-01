module
public import QuartetApprox.TreeWordGlobalMinimum
@[expose] public section
namespace QuartetApprox.TreeWordGlobal
open WordProgram TreeWordClasses TreeWordLocalCollection
open TreeWordRelabel (unary)
set_option maxRecDepth 16000
set_option synthInstance.maxSize 60000

def evaluateProgram (b R count : Nat) (countR : count ≤ R) (backend installer : Machine) (T : Tree Nat) :=
  sequence (candidateProgram b R count countR backend installer T)
    (sequence (TreeWordRootedScoreCall.program (slot b R) (layout b R).profile) (minimumProgram b R))
def evaluateClock (b R count n CB dB CI dI S : Nat) (T : Tree Nat) :=
  candidateClock b R count n CB dB CI dI S T+(TreeWordRootedScoreCall.clock S+TreeWordMinimum.clock S+1)+1
def SavedFrame (b R : Nat) (final reference : RegisterFile (registers b R)) : Prop :=
  ∀ j,44 ≤ j.val → LoopProtected (layout b R) (loop b R) j →
    j≠localBuffer b R → j≠anchorBuffer b R → final j=reference j

theorem outside_minimum (b R : Nat) (j : Fin 44) (hj : 32 ≤ j.val) :
    ¬∃ i : Fin 32,slot b R i=minimumSlot b R j := by
  rintro ⟨i,he⟩
  have hv := congrArg Fin.val he
  change i.val=j.val at hv
  have hi := i.isLt
  omega

/-- One complete, genuinely executed candidate-and-minimum update. The
chosen min-cut outputs may use any ties allowed by the implemented solver. -/
theorem evaluate_runs (b R count : Nat) (countR : count ≤ R)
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
    (memorySize : TreeWordCandidate.memory b T (inputCode 3 n data).length ≤ S)
    (best : Tree Nat) (bestValid : onLabels n best)
    (bestWord : r (minimumSlot b R 32)=outputCode best)
    (bestScore : r (minimumSlot b R 33)=unary (score 3 n data best)) :
    let B := TreeWordTemplate.rename (TreeWordTemplate.anchorLabel anchors) T
    let extra := TreeWordClassData.extra n anchors T
    let loc := TreeWordClassData.placement anchors T (indexFunction anchors T data edits bounded)
    (evaluateProgram b R count countR backend installer T).Runs (evaluateClock b R count n CB dB CI dI S T) r
      (fun final => ∃ N : Fin (edgeNames T).length → Tree Nat,
        (∀ i,GoodLocal B extra loc (completeRequests n data) (actualEdge anchors T i) (N i)) ∧
        ∃ next : Tree Nat,onLabels n next ∧ final (minimumSlot b R 32)=outputCode next ∧
          final (minimumSlot b R 33)=unary (score 3 n data next) ∧
          score 3 n data next ≤ score 3 n data best ∧
          score 3 n data next ≤ score 3 n data (TreeWordInstallerCall.result T anchors (localFamily anchors T N)) ∧
          WordBound S final ∧ SavedFrame b R final r) := by
  obtain ⟨built,hbuild,N,hgood,hcode,hvalid,hbuildSmall,hbuildFrame⟩ := candidate_runs b R count countR
    backend installer CB dB CI dI backendSpec T valid installerSpec edits bounded n S anchors ordered hn data r small
      input anchorWords one two editWords boundWord memorySize
  let candidate := TreeWordInstallerCall.result T anchors (localFamily anchors T N)
  have profileFrame : built.registers (layout b R).profile=r (layout b R).profile := hbuildFrame _
    (loopProtected_core (layout_valid b R) (loop_valid b R) 0 (by decide) (by decide) (by decide) (by decide))
    (buffer_outside_saved b R (localBuffer b R) (by change 54 ≤ 54 ∧ 54 ≤ 55; decide) (.inl 0)).symm
    (buffer_outside_saved b R (anchorBuffer b R) (by change 54 ≤ 55 ∧ 55 ≤ 55; decide) (.inl 0)).symm
  have builtBestWord : built.registers (minimumSlot b R 32)=outputCode best :=
    (hbuildFrame _ (minimum_protected b R 32 (by decide)) (minimum_ne_buffers b R 32).1
      (minimum_ne_buffers b R 32).2).trans bestWord
  have builtBestScore : built.registers (minimumSlot b R 33)=unary (score 3 n data best) :=
    (hbuildFrame _ (minimum_protected b R 33 (by decide)) (minimum_ne_buffers b R 33).1
      (minimum_ne_buffers b R 33).2).trans bestScore
  have nS : n ≤ S := by
    have h := (TreeWordCandidate.memory_classes b T n _ (TreeWordCandidate.input_length n data)).trans memorySize
    omega
  obtain ⟨scored,hscore,htree,hcount,hscoreSmall,hscoreFrame⟩ := TreeWordRootedScoreCall.score_runs (slot b R)
    (slot_injective b R) (layout b R).profile ((layout_valid b R).core_outside 0) n S data candidate hvalid
      built.registers hbuildSmall hcode (profileFrame.trans input) nS
  have scoredBestWord : scored.registers (minimumSlot b R 32)=outputCode best :=
    (hscoreFrame _ (outside_minimum b R 32 (by decide))).trans builtBestWord
  have scoredBestScore : scored.registers (minimumSlot b R 33)=unary (score 3 n data best) :=
    (hscoreFrame _ (outside_minimum b R 33 (by decide))).trans builtBestScore
  obtain ⟨final,hminimum,hnextValid,hnextWord,hnextScore,hfinalSmall,hminimumFrame⟩ :=
    minimum_runs b R n S data candidate best hvalid bestValid scored.registers hscoreSmall htree hcount scoredBestWord scoredBestScore
  have htail := sequence_eval (TreeWordRootedScoreCall.program (slot b R) (layout b R).profile)
    (minimumProgram b R) _ _ _ _ _ hscore hminimum
  have hall := sequence_eval (candidateProgram b R count countR backend installer T)
    (sequence (TreeWordRootedScoreCall.program (slot b R) (layout b R).profile) (minimumProgram b R))
    _ _ _ _ _ hbuild htail
  refine ⟨_,hall,N,hgood,selected n data candidate best,hnextValid,hnextWord,hnextScore,?_,?_,hfinalSmall,?_⟩
  · rw [selected_score]
    exact Nat.min_le_right _ _
  · rw [selected_score]
    exact Nat.min_le_left _ _
  · intro j hj hp hl ha
    change final.registers j=r j
    rw [hminimumFrame j hj]
    have hout : ¬∃ i,slot b R i=j := by
      rintro ⟨i,he⟩
      have hv := congrArg Fin.val he
      change i.val=j.val at hv
      have hi := i.isLt
      omega
    rw [hscoreFrame j hout]
    exact hbuildFrame j hp hl ha

end QuartetApprox.TreeWordGlobal
