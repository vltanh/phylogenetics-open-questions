module
public import QuartetApprox.TreeWordGlobalBest
public import QuartetApprox.TreeWordGlobalScore
@[expose] public section
namespace QuartetApprox.TreeWordGlobal
open WordProgram TreeWordClasses TreeWordLocalCollection
open TreeWordRelabel (unary)
set_option maxRecDepth 16000
set_option synthInstance.maxSize 60000

def initialProgram (b R : Nat) (backend installer : Machine) (T : Tree Nat) :=
  sequence (candidateScoreProgram b R 0 (Nat.zero_le R) backend installer T) (initializeBestProgram b R)
def initialClock (b R n CB dB CI dI S : Nat) (T : Tree Nat) :=
  candidateScoreClock b R 0 n CB dB CI dI S T+(20*(S+1)+1)+1

/-- A fixed template and the seeded anchors0,...,b−1 initialize the
saved best tree before the exhaustive variable-tuple search begins. -/
theorem initial_runs (b R : Nat) (backend installer : Machine) (CB dB CI dI : Nat)
    (backendSpec : TreeWordLocalBackend.Spec backend CB dB)
    (T : Tree Nat) (valid : onLabels b T) (installerSpec : TreeWordInstallerCall.Spec b T installer CI dI)
    (n S : Nat) (bn : b ≤ n) (data : Profile) (r : RegisterFile (registers b R)) (small : WordBound S r)
    (input : r (layout b R).profile=inputCode 3 n data)
    (anchorWords : ∀ i : Fin b,r ((layout b R).anchor i)=unary i.val)
    (one : r (layout b R).one=unary 1) (two : r (layout b R).two=unary 2)
    (boundWord : r (loop b R 0)=unary n)
    (memorySize : TreeWordCandidate.memory b T (inputCode 3 n data).length ≤ S) :
    (initialProgram b R backend installer T).Runs (initialClock b R n CB dB CI dI S T) r (fun final =>
      ∃ best : Tree Nat,onLabels n best ∧ final (minimumSlot b R 32)=outputCode best ∧
        final (minimumSlot b R 33)=unary (score 3 n data best) ∧ WordBound S final ∧ SavedFrame b R final r) := by
  let anchors : Fin b → Nat := fun i => i.val
  have ordered : StrictMono anchors := by intro i j hi; exact hi
  have boundedAnchors (i : Fin b) : anchors i<n := i.isLt.trans_le bn
  have editWords : TreeWordCorrection.SourceWords (editSources b R 0 (Nat.zero_le R)) [] r := by
    change TreeWordCorrection.SourceWords [] [] r
    exact List.Forall₂.nil
  obtain ⟨scored,hscore,N,hgood,hcode,hcount,hvalid,hscoreSmall,hscoreFrame⟩ := candidate_score_runs b R 0
    (Nat.zero_le R) backend installer CB dB CI dI backendSpec T valid installerSpec [] (by intro _ hm; cases hm)
    n S anchors ordered boundedAnchors data r small input anchorWords one two editWords boundWord memorySize
  let best := TreeWordInstallerCall.result T anchors (localFamily anchors T N)
  obtain ⟨copied,hcopy,hbestWord,hbestScore,hcopySmall,hcopyFrame⟩ := initialize_best_runs b R S scored.registers hscoreSmall
  have hall := sequence_eval (candidateScoreProgram b R 0 (Nat.zero_le R) backend installer T)
    (initializeBestProgram b R) _ _ _ _ _ hscore hcopy
  refine ⟨_,hall,best,hvalid,hbestWord.trans hcode,hbestScore.trans hcount,hcopySmall,?_⟩
  intro j hj hp hl ha
  change copied.registers j=r j
  rw [hcopyFrame j hj]
  exact hscoreFrame j hp hl ha

end QuartetApprox.TreeWordGlobal
