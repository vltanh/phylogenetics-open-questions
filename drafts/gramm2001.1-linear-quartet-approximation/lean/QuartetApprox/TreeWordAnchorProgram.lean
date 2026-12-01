module
public import QuartetApprox.TreeWordAnchorSetup
public import QuartetApprox.MachineCompilerPolynomial
@[expose] public section
namespace QuartetApprox.TreeWordAnchor
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

def afterFirst (M : Machine) := sequence (evaluate M) initializeBest
def prefixProgram (M : Machine) := sequence setup (afterFirst M)
def finishProgram (M : Machine) := sequence (loop M) output
def program (M : Machine) := sequence (prefixProgram M) (finishProgram M)

def prefixClock (C d S : Nat) : Nat :=
  20*(S+1)+(evaluateClock C d S+(20*(S+1)+1)+1)+1
def wholeClock (C d S : Nat) : Nat := prefixClock C d S+(loopClock C d S+10*(S+1)+1)+1

theorem prefix_runs (M : Machine) (n C d S : Nat) (positive : 0< n) (data : Profile) (R : Nat → Tree Nat)
    (inputSize : (inputCode 4 n data).length≤ S) (valid : onLabels (n-1) (R 0))
    (exec : executes M (inputCode 3 (n-1) (normalizedAnchorData 0 data)) (outputCode (R 0))
      (C*((inputCode 3 (n-1) (normalizedAnchorData 0 data)).length+1)^d))
    (codeSize : (outputCode (anchorCandidate 0 (R 0))).length≤ S) :
    (prefixProgram M).Runs (prefixClock C d S) (initialRegisters (inputCode 4 n data))
      (fun final => WordBound S final ∧ Code n data R 0 final) := by
  obtain ⟨first,hfirst,hseed⟩ := setup_runs n S data inputSize
  have hevaluate := evaluate_runs M n 0 C d S data positive inputSize (R 0) valid exec codeSize
    (seedFile n data) (by simp [seedFile]) (by simp [seedFile,unary])
    (seed_ready n data) (seed_bound n S data inputSize)
  obtain ⟨second,hsecond,hp⟩ := hevaluate
  rcases hp with ⟨hcode,hscore,hready,hbound,hprotected⟩
  obtain ⟨third,hthird,hq⟩ := initialize_runs n S second.registers hready hbound
  rcases hq with ⟨hbestCode,hbestScore,hfinalReady,hfinalBound,hfinalProtected⟩
  have hfinalCode : Code n data R 0 third.registers := by
    refine ⟨positive,?_,?_,hfinalReady,?_,?_⟩
    · calc
        _ = second.registers 34 := hfinalProtected 34 (by decide)
        _ = seedFile n data 34 := hprotected 34 (by decide)
        _ = _ := by simp [seedFile]
    · calc
        _ = second.registers 35 := hfinalProtected 35 (by decide)
        _ = seedFile n data 35 := hprotected 35 (by decide)
        _ = _ := by simp [seedFile]
    · exact hbestCode.trans hcode
    · exact hbestScore.trans hscore
  have hlast := sequence_eval (evaluate M) initializeBest _ _ second _ third hsecond hthird
  have hall := sequence_eval setup (afterFirst M) _ _ first _ _ hfirst (by
    simpa only [hseed,afterFirst,WordProgram.sequence,WordConfig.mapState] using hlast)
  refine ⟨⟨.second (.second third.state),third.registers⟩,?_,hfinalBound,hfinalCode⟩
  rw [show (prefixProgram M).start=.first setup.start from rfl]
  simpa only [prefixProgram,prefixClock,WordConfig.mapState] using hall

/-- Complete deterministic anchor enumeration, including the first real
candidate, actual score/minimum updates, and literal output extraction. -/
theorem program_runs (M : Machine) (n C d S : Nat) (positive : 0< n) (data : Profile) (R : Nat → Tree Nat)
    (inputSize : (inputCode 4 n data).length≤ S)
    (valid : ∀ a,a< n → onLabels (n-1) (R a))
    (exec : ∀ a,a< n → executes M (inputCode 3 (n-1) (normalizedAnchorData a data)) (outputCode (R a))
      (C*((inputCode 3 (n-1) (normalizedAnchorData a data)).length+1)^d))
    (codeSize : ∀ a,a< n → (outputCode (anchorCandidate a (R a))).length≤ S) :
    (program M).Runs (wholeClock C d S) (initialRegisters (inputCode 4 n data))
      (fun final => ∃ best,best< n ∧
        (∀ a,a< n → candidateCost n data R best≤ candidateCost n data R a) ∧
        final 0=outputCode (anchorCandidate best (R best))) := by
  obtain ⟨first,hfirst,hp⟩ := prefix_runs M n C d S positive data R inputSize
    (valid 0 positive) (exec 0 positive) (codeSize 0 positive)
  obtain ⟨second,hsecond,hq⟩ := loop_runs M n C d S data R inputSize valid exec codeSize first.registers hp.1 hp.2
  let best := (List.range n).foldl (fun best a => nextBest (candidateCost n data R) a best) 0
  have hbest := fold_best_minimum n positive (candidateCost n data R)
  obtain ⟨third,hthird,hr⟩ := copy_runs outputSlots copySlots_injective.2.2.2.2.1 S second.registers hq.1
  have houtput : third.registers 0=outputCode (anchorCandidate best (R best)) := by
    rw [hr.1]
    have hcopy : copyRegisters outputSlots second.registers 0=second.registers 32 := by
      simp [copyRegisters,outputSlots,Function.update]
    exact hcopy.trans hq.2.2.2.2.2.1
  have hlast := sequence_eval (loop M) output _ _ second _ third hsecond hthird
  have hall := sequence_eval (prefixProgram M) (finishProgram M) _ _ first _ _ hfirst (by
    simpa only [finishProgram,WordProgram.sequence,WordConfig.mapState] using hlast)
  refine ⟨⟨.second (.second third.state),third.registers⟩,?_,best,hbest.1,hbest.2,houtput⟩
  rw [show (program M).start=.first (prefixProgram M).start from rfl]
  simpa only [program,wholeClock,WordConfig.mapState] using hall

theorem program_finite (M : Machine) : Finite (Control (program M)) := by
  letI := AnchorCandidateMachine.programFintype M
  infer_instance

noncomputable def programFintype (M : Machine) : Fintype (Control (program M)) :=
  letI : Finite (Control (program M)) := program_finite M
  Fintype.ofFinite _

end QuartetApprox.TreeWordAnchor
