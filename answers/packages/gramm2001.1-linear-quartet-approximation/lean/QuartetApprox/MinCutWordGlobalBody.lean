module
public import QuartetApprox.MinCutWordGlobalProcess
@[expose] public section
namespace QuartetApprox.MinCut.Word.Global
open WordProgram

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem runs_body {n : Nat} (positive : 0<n) (c : Flow.Capacity (Fin n)) (W S k : Nat)
    (capacityBound : ∀ x y,c x y≤W) (index : k<n) (sourceBound : ∑ y,c ⟨0,positive⟩ y≤W)
    (r : RegisterFile 39) (size : WordBound S r) (big : storageBound n W≤S)
    (hcap : r 0=capacityArray c) (hW : r 5=List.replicate W true)
    (hn : r 17=List.replicate n true) (hk : r 24=List.replicate k true)
    (progress : Progress c ⟨0,positive⟩ k r) :
    bodyProgram.Runs (5000*(S+1)^5) r (fun out => StreamFrame bodyWrites out r ∧ WordBound S out ∧
      Progress c ⟨0,positive⟩ (k+1) out) := by
  have continuation : (chooseProgram processProgram (haltProgram 39) (wordStatus (r 24) == .nonempty)).Runs
      (4500*(S+1)^5) r (fun out => StreamFrame bodyWrites out r ∧ WordBound S out ∧
        Progress c ⟨0,positive⟩ (k+1) out) := by
    by_cases zero : k=0
    · subst k
      have empty : r 24=[] := by simpa only [List.replicate_zero] using hk
      have bit : (wordStatus (r 24) == WordTestState.nonempty)=false := by rw [empty]; decide
      rw [bit]
      have nextProgress : Progress c ⟨0,positive⟩ (0+1) r := by
        obtain ⟨old,prior,words⟩ := progress
        cases old with
        | none => exact ⟨none,by change 0+1≤1; omega,words⟩
        | some p => have impossible : 1<0 := prior.1; omega
      have run : (haltProgram 39).Runs 1 r (fun out => StreamFrame bodyWrites out r ∧ WordBound S out ∧
          Progress c ⟨0,positive⟩ (0+1) out) :=
        ⟨⟨(),r⟩,haltProgram_eval r,(fun _ _ => rfl),size,nextProgress⟩
      have one : 1≤(S+1)^5 := Nat.one_le_pow 5 (S+1) (by omega)
      exact MaxFlow.choose_no _ _ _ _ _ (run.mono (by omega))
    · have nonempty : r 24≠[] := by
        intro h
        have length := congrArg List.length (hk.symm.trans h)
        simp only [List.length_replicate,List.length_nil] at length
        exact zero length
      have bit : (wordStatus (r 24) == WordTestState.nonempty)=true := by
        rw [wordStatus,ite_eq_right nonempty]
        decide
      rw [bit]
      exact MaxFlow.choose_yes _ _ _ _ _ (runs_process positive c W S k capacityBound ⟨k,index⟩ rfl
        (by change 0<k; omega) sourceBound r size big hcap hW hn hk progress)
  obtain ⟨last,he,hp⟩ := continuation
  have test := eval_wordStatus (24 : Fin 40) r
  have whole := branch_eval (WordTest.program (24 : Fin 40))
    (fun q => chooseProgram processProgram (haltProgram 39) (q == .nonempty))
    3 ⟨.read,r⟩ ⟨wordStatus (r 24),r⟩ (4500*(S+1)^5) last test he
  have run : bodyProgram.Runs (4500*(S+1)^5+4) r
      (fun out => StreamFrame bodyWrites out r ∧ WordBound S out ∧ Progress c ⟨0,positive⟩ (k+1) out) := by
    refine ⟨last.mapState (BranchState.second (wordStatus (r 24))),?_,hp⟩
    simpa only [bodyProgram,WordProgram.branch,WordTest.program,WordConfig.mapState,
      show 3+4500*(S+1)^5+1=4500*(S+1)^5+4 by omega] using whole
  have one : 1≤(S+1)^5 := Nat.one_le_pow 5 (S+1) (by omega)
  exact run.mono (by omega)

end QuartetApprox.MinCut.Word.Global
