module
public import QuartetApprox.TreeWordAnchorReady
@[expose] public section
namespace QuartetApprox.TreeWordAnchor
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 4000
set_option synthInstance.maxSize 10000

def afterCandidate := sequence copyProfile scoreProgram
def candidateThenScore (M : Machine) := sequence (candidateProgram M) afterCandidate
def evaluate (M : Machine) := sequence copyCandidate (candidateThenScore M)
def body (M : Machine) := sequence (evaluate M) minimumProgram

def evaluateClock (C d S : Nat) : Nat :=
  10*(S+1)+(AnchorCandidateMachine.polyClock C d S+(10*(S+1)+TreeWordScore.clock S+1)+1)+1

def bodyClock (C d S : Nat) : Nat := evaluateClock C d S+TreeWordMinimum.clock S+1

theorem evaluate_runs (M : Machine) (n a C d S : Nat) (data : Profile) (ha : a< n)
    (inputSize : (inputCode 4 n data).length≤ S) (R : Tree Nat) (valid : onLabels (n-1) R)
    (exec : executes M (inputCode 3 (n-1) (normalizedAnchorData a data)) (outputCode R)
      (C*((inputCode 3 (n-1) (normalizedAnchorData a data)).length+1)^d))
    (codeSize : (outputCode (anchorCandidate a R)).length≤ S)
    (r : Registers) (input : r 34=inputCode 4 n data) (anchor : r 36=unary a)
    (ready : Ready n r) (bound : WordBound S r) :
    (evaluate M).Runs (evaluateClock C d S) r (fun final =>
      final 15=outputCode (anchorCandidate a R) ∧
      final 20=unary (score 4 n data (anchorCandidate a R)) ∧ Ready n final ∧ WordBound S final ∧
      ∀ j∈evalProtected,final j=r j) := by
  let r1 := copyRegisters candidateCopySlots r
  have hcopy := copyProgram_eval candidateCopySlots copySlots_injective.1 r
  have hcopyBound := copy_wordBound candidateCopySlots S r bound
  have hcopyReady := Ready.copy n r ready candidateCopySlots ready_copy_safe.1
  have hcopyClock : (r (candidateCopySlots 1)).length+(r (candidateCopySlots 2)).length+
      7*(r (candidateCopySlots 0)).length+10≤ 10*(S+1) := by
    have h0 := bound (candidateCopySlots 0)
    have h1 := bound (candidateCopySlots 1)
    have h2 := bound (candidateCopySlots 2)
    omega
  have hcopyRun : copyCandidate.Runs (10*(S+1)) r (fun final => final=r1) :=
    (show copyCandidate.Runs ((r (candidateCopySlots 1)).length+(r (candidateCopySlots 2)).length+
      7*(r (candidateCopySlots 0)).length+10) r (fun final => final=r1) from ⟨_,hcopy,rfl⟩).mono hcopyClock
  obtain ⟨first,hfirst,hfirstReg⟩ := hcopyRun
  have hprotected1 (j : Fin 66) (hj : j∈evalProtected) : r1 j=r j :=
    copyRegisters_frame candidateCopySlots r j (protected_copy_safe.1 j hj).1 (protected_copy_safe.1 j hj).2
  have hcand := candidate_call_runs M n a C d S data ha inputSize R valid exec codeSize r1
    (by simpa [r1,copyRegisters,candidateCopySlots,Function.update] using input)
    (by simpa [r1,copyRegisters,candidateCopySlots,Function.update] using anchor)
    hcopyReady.1 hcopyReady.2.1 hcopyReady.2.2 hcopyBound
  obtain ⟨second,hsecond,hcandPost⟩ := hcand
  rcases hcandPost with ⟨hcode2,hclean2,hprep2,hacc2,hbound2,hanchor2,houtside2⟩
  have hready2 : Ready n second.registers := ⟨hclean2,hprep2,hacc2⟩
  have hprotected2 (j : Fin 66) (hj : j∈evalProtected) : second.registers j=r j := by
    rcases protected_candidate_safe j hj with hj36 | hjOutside
    · subst j
      exact hanchor2.trans (hprotected1 36 (by decide))
    · exact (houtside2 j hjOutside).trans (hprotected1 j hj)
  let r3 := copyRegisters profileCopySlots second.registers
  have hprofile := copy_runs profileCopySlots copySlots_injective.2.1 S second.registers hbound2
  obtain ⟨third,hthird,hprofilePost⟩ := hprofile
  have hthirdReg : third.registers=r3 := hprofilePost.1
  have hready3 : Ready n r3 := Ready.copy n second.registers hready2 profileCopySlots ready_copy_safe.2
  have hcode3 : r3 15=outputCode (anchorCandidate a R) := by
    simpa [r3,copyRegisters,profileCopySlots,Function.update] using hcode2
  have hinput3 : r3 18=inputCode 4 n data := by
    have hinput2 := (hprotected2 34 (by decide)).trans input
    simpa [r3,copyRegisters,profileCopySlots,Function.update] using hinput2
  have hvalid := expanded_tree_valid n a ha R valid
  have hscore := score_call_runs n S data (anchorCandidate a R) hvalid
    ((inputCode_n_le n data).trans inputSize) codeSize inputSize r3
    (by simpa only [hthirdReg] using hprofilePost.2) hready3.1 hcode3 hinput3
  obtain ⟨fourth,hfourth,hscorePost⟩ := hscore
  rcases hscorePost with ⟨hcode4,hscore4,hsource4,hclean4,hbound4,houtside4⟩
  have hready4 : Ready n fourth.registers := evaluate_preserves_ready n r3 fourth.registers hready3 hclean4 houtside4
  have hprotected4 (j : Fin 66) (hj : j∈evalProtected) : fourth.registers j=r j := by
    calc
      _ = r3 j := houtside4 j (protected_score_safe j hj)
      _ = second.registers j := copyRegisters_frame profileCopySlots second.registers j
        (protected_copy_safe.2 j hj).1 (protected_copy_safe.2 j hj).2
      _ = _ := hprotected2 j hj
  have hlast := sequence_eval copyProfile scoreProgram _ _ third _ fourth hthird (by
    simpa only [hthirdReg] using hfourth)
  have hmiddle := sequence_eval (candidateProgram M) afterCandidate _ _ second _ _ hsecond hlast
  have hall := sequence_eval copyCandidate (candidateThenScore M) _ _ first _ _ hfirst (by
    simpa only [hfirstReg,candidateThenScore,WordProgram.sequence,WordConfig.mapState] using hmiddle)
  refine ⟨⟨.second (.second (.second fourth.state)),fourth.registers⟩,?_,hcode4,hscore4,hready4,hbound4,?_⟩
  · rw [show (evaluate M).start=.first copyCandidate.start from rfl]
    simpa only [evaluateClock,evaluate,candidateThenScore,afterCandidate,WordConfig.mapState] using hall
  · exact hprotected4

theorem body_runs (M : Machine) (n a C d S : Nat) (data : Profile) (ha : a< n)
    (inputSize : (inputCode 4 n data).length≤ S) (R : Tree Nat) (valid : onLabels (n-1) R)
    (exec : executes M (inputCode 3 (n-1) (normalizedAnchorData a data)) (outputCode R)
      (C*((inputCode 3 (n-1) (normalizedAnchorData a data)).length+1)^d))
    (codeSize : (outputCode (anchorCandidate a R)).length≤ S)
    (r : Registers) (input : r 34=inputCode 4 n data) (anchor : r 36=unary a)
    (ready : Ready n r) (bound : WordBound S r) (best : Nat) (hbest : r 33=unary best) :
    (body M).Runs (bodyClock C d S) r (fun final =>
      final 32=(if score 4 n data (anchorCandidate a R)< best then outputCode (anchorCandidate a R) else r 32) ∧
      final 33=unary (min (score 4 n data (anchorCandidate a R)) best) ∧ Ready n final ∧ WordBound S final ∧
      ∀ j∈bodyProtected,final j=r j) := by
  obtain ⟨first,hfirst,hp⟩ := evaluate_runs M n a C d S data ha inputSize R valid exec codeSize r input anchor ready bound
  rcases hp with ⟨hcode,hscore,hready,hbound,hprotected⟩
  have hbestFirst : first.registers 33=unary best := (hprotected 33 (by decide)).trans hbest
  obtain ⟨second,hsecond,hq⟩ := minimum_call_runs (score 4 n data (anchorCandidate a R)) best S first.registers hbound hready.1 hscore hbestFirst
  rcases hq with ⟨hselect,hmin,hclean,hfinalBound,houtside⟩
  have hfinalReady := minimum_preserves_ready n first.registers second.registers hready houtside
  have hselect' : second.registers 32=(if score 4 n data (anchorCandidate a R)< best then outputCode (anchorCandidate a R) else r 32) := by
    simpa only [hcode,hprotected 32 (by decide)] using hselect
  have hall := sequence_eval (evaluate M) minimumProgram _ _ first _ second hfirst hsecond
  refine ⟨⟨.second second.state,second.registers⟩,?_,hselect',hmin,hfinalReady,hfinalBound,?_⟩
  · rw [show (body M).start=.first (evaluate M).start from rfl]
    simpa only [body,bodyClock,WordConfig.mapState] using hall
  · intro j hj
    exact (houtside j (protected_minimum_safe j hj)).trans (hprotected j
      ((by decide : bodyProtected⊆evalProtected) hj))

end QuartetApprox.TreeWordAnchor
