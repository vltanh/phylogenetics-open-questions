module
public import QuartetApprox.MinCutWordMaxFlowReact
@[expose] public section
namespace QuartetApprox.MinCut.Word.MaxFlow
open WordProgram

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem runs_live {n : Nat} (positive : 0<n) (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (W S value : Nat) (capacityBound : ∀ x y,c x y≤W) (skew : ∀ x y,f x y= -f y x)
    (bound : ∀ x y,f x y≤(c x y : Int)) (t : Fin n) (r : RegisterFile 31)
    (size : WordBound S r) (big : storageBound n W≤S) (countBound : value+1≤S)
    (hcap : r 0=capacityArray c) (hflow : r 1=flowArray W f)
    (hW : r 5=List.replicate W true) (hn : r 17=List.replicate n true) (ht : r 24=nodeWord t)
    (count : r 25=List.replicate value true) (flag : r 14=[]) (live : r 26=[]) :
    liveProgram.Runs (2200*(S+1)^4) r (fun out => StreamFrame attemptWrites out r ∧ WordBound S out ∧
      Code W (Flow.attempt (List.finRange n) c ⟨0,positive⟩ t ⟨f,value,none⟩) out) := by
  let s : Fin n := ⟨0,positive⟩
  obtain ⟨first,he,hp⟩ := runs_prepare positive c f W S capacityBound skew bound t r size big hcap hflow hW hn ht flag
  have firstFlow : first.registers 1=flowArray W f := (hp.1 1 (by decide)).trans hflow
  have firstCount : first.registers 25=List.replicate value true := (hp.1 25 (by decide)).trans count
  have firstLive : first.registers 26=[] := (hp.1 26 (by decide)).trans live
  have run := runs_react c f W S value capacityBound skew bound s t first.registers hp.2.1 big countBound
    firstFlow firstCount hp.2.2.2.2 firstLive hp.2.2.1 hp.2.2.2.1
  obtain ⟨last,hlast,hq⟩ := run
  have whole := sequence_eval prepare react _ _ _ _ _ he hlast
  have result : liveProgram.Runs (1000*(S+1)^4+(1100*(S+1)^2+4)+1) r
      (fun out => StreamFrame attemptWrites out r ∧ WordBound S out ∧
        Code W (Flow.attempt (List.finRange n) c s t ⟨f,value,none⟩) out) := by
    refine ⟨last.mapState .second,?_,?_,hq.2⟩
    · simpa only [liveProgram,WordProgram.sequence,WordConfig.mapState] using whole
    · intro j hj
      have outside : ∀ j : Fin 32,j∉attemptWrites → j∉prepWrites := by decide
      exact (hq.1 j hj).trans (hp.1 j (outside j hj))
  apply result.mono
  have one : 1≤(S+1)^2 := Nat.one_le_pow 2 (S+1) (by omega)
  have square : (S+1)^2≤(S+1)^4 := by
    calc
      _ ≤ (S+1)^2*(S+1)^2 := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right ((S+1)^2) one
      _ = _ := by ring
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem runs_attempt {n : Nat} (positive : 0<n) (c : Flow.Capacity (Fin n))
    (W S : Nat) (capacityBound : ∀ x y,c x y≤W) (t : Fin n)
    (old : Flow.Runtime (Fin n)) (valid : old.Valid c ⟨0,positive⟩ t)
    (sourceBound : ∑ y,c ⟨0,positive⟩ y≤W) (r : RegisterFile 31)
    (size : WordBound S r) (big : storageBound n W≤S)
    (hcap : r 0=capacityArray c) (hW : r 5=List.replicate W true)
    (hn : r 17=List.replicate n true) (ht : r 24=nodeWord t) (code : Code W old r) :
    attemptProgram.Runs (2500*(S+1)^4) r (fun out => StreamFrame attemptWrites out r ∧ WordBound S out ∧
      Code W (Flow.attempt (List.finRange n) c ⟨0,positive⟩ t old) out) := by
  let s : Fin n := ⟨0,positive⟩
  have continuation : (chooseProgram (haltProgram 31) liveProgram (wordStatus (r 26) == .nonempty)).Runs
      (2200*(S+1)^4) r (fun out => StreamFrame attemptWrites out r ∧ WordBound S out ∧
        Code W (Flow.attempt (List.finRange n) c s t old) out) := by
    cases hs : old.stopped with
    | none =>
      have live : r 26=[] := by simpa only [Code,hs] using code.2.2.2
      have bit : (wordStatus (r 26) == WordTestState.nonempty)=false := by rw [live]; decide
      rw [bit]
      have vBound : old.value≤W := valid.value_bound c s t old W sourceBound
      have budget : W+1≤ storageBound n W := by unfold storageBound; omega
      have countBound : old.value+1≤S := (Nat.add_le_add_right vBound 1).trans (budget.trans big)
      have run := runs_live positive c old.flow W S old.value capacityBound valid.1 valid.2.1 t r
        size big countBound hcap code.1 hW hn ht code.2.1 code.2.2.1 live
      have oldEq : (⟨old.flow,old.value,none⟩ : Flow.Runtime (Fin n))=old := by
        cases old
        cases hs
        rfl
      exact choose_no _ _ _ _ _ (by simpa only [oldEq] using run)
    | some state =>
      have closedCode : r 26=[true] ∧ r 2=stateArray state := by simpa only [hs] using code.2.2.2
      have live : r 26=[true] := closedCode.1
      have bit : (wordStatus (r 26) == WordTestState.nonempty)=true := by rw [live]; decide
      rw [bit]
      have run : (haltProgram 31).Runs 1 r (fun out => StreamFrame attemptWrites out r ∧ WordBound S out ∧
          Code W (Flow.attempt (List.finRange n) c s t old) out) := by
        refine ⟨⟨(),r⟩,haltProgram_eval r,(fun _ _ => rfl),size,?_⟩
        simpa only [Flow.attempt,hs] using code
      have one : 1≤(S+1)^4 := Nat.one_le_pow 4 (S+1) (by omega)
      exact choose_yes _ _ _ _ _ (run.mono (by omega))
  obtain ⟨last,he,hp⟩ := continuation
  have test := eval_wordStatus (26 : Fin 32) r
  have whole := branch_eval (WordTest.program (26 : Fin 32))
    (fun q => chooseProgram (haltProgram 31) liveProgram (q == .nonempty))
    3 ⟨.read,r⟩ ⟨wordStatus (r 26),r⟩ (2200*(S+1)^4) last test he
  have result : attemptProgram.Runs (2200*(S+1)^4+4) r
      (fun out => StreamFrame attemptWrites out r ∧ WordBound S out ∧
        Code W (Flow.attempt (List.finRange n) c s t old) out) := by
    refine ⟨last.mapState (BranchState.second (wordStatus (r 26))),?_,hp⟩
    simpa only [attemptProgram,WordProgram.branch,WordTest.program,WordConfig.mapState,
      show 3+2200*(S+1)^4+1=2200*(S+1)^4+4 by omega] using whole
  have one : 1≤(S+1)^4 := Nat.one_le_pow 4 (S+1) (by omega)
  exact result.mono (by omega)

end QuartetApprox.MinCut.Word.MaxFlow
