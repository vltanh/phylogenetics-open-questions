module
public import QuartetApprox.MinCutWordGlobalSelectDefs
@[expose] public section
namespace QuartetApprox.MinCut.Word.Global
open WordProgram

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem runs_compare {n : Nat} (old next : Pick n) (r : RegisterFile 39) (S : Nat)
    (size : WordBound S r) (positive : 1≤S) (paths : r 2=stateArray next.state)
    (value : r 25=List.replicate next.value true) (best : BestWords (some old) r) :
    compareProgram.Runs (100*(S+1)) r (fun out => StreamFrame selectWrites out r ∧ WordBound S out ∧
      BestWords (some (chosen (some old) next)) out) := by
  let compared := UnaryCompare.compareRegisters compareSlots next.value old.value r
  have hnew : r (compareSlots 0)=List.replicate next.value true := by simpa [compareSlots] using value
  have hold : r (compareSlots 1)=List.replicate old.value true := by simpa [compareSlots] using best.2.2
  have newBound : next.value≤S := by simpa only [value,List.length_replicate] using size 25
  have oldBound : old.value≤S := by simpa only [best.2.2,List.length_replicate] using size 33
  have sz : WordBound S compared := compareRegisters_size compareSlots next.value old.value S r size newBound oldBound
  have cpaths : compared 2=stateArray next.state := (compared_fixed _ _ r 2 (by decide)).trans paths
  have cvalue : compared 25=List.replicate next.value true := (compared_fixed _ _ r 25 (by decide)).trans value
  have cbest : BestWords (some old) compared :=
    ⟨(compared_fixed _ _ r 34 (by decide)).trans best.1,
      (compared_fixed _ _ r 32 (by decide)).trans best.2.1,
      (compared_fixed _ _ r 33 (by decide)).trans best.2.2⟩
  have clock := compareClock_linear compareSlots next.value old.value S r size hnew hold
  by_cases improve : next.value<old.value
  · have hflag := (compareTerminal_lt compareSlots next.value old.value).mpr improve
    have run := runs_save next compared S sz positive cpaths cvalue
    have result := runs_compareGuard_yes compareSlots compareSlots_injective .lt saveProgram (haltProgram 39)
      next.value old.value r (30*(S+1))
      (fun out => StreamFrame selectWrites out r ∧ WordBound S out ∧ BestWords (some next) out)
      hnew hold hflag (run.post (fun out hp => ⟨fun j hj => (hp.1 j hj).trans (compared_frame _ _ r j hj),hp.2⟩))
    apply (result.mono (by omega)).post
    intro out hp
    simpa only [chosen,ite_eq_left improve] using hp
  · have hflag : compareTerminal compareSlots (.second (.second (UnaryCompare.result next.value old.value)))≠some .lt := by
      intro h
      exact improve ((compareTerminal_lt compareSlots next.value old.value).mp h)
    have run : (haltProgram 39).Runs 1 compared (fun out => StreamFrame selectWrites out r ∧ WordBound S out ∧
        BestWords (some old) out) := ⟨⟨(),compared⟩,haltProgram_eval compared,compared_frame _ _ r,sz,cbest⟩
    have result := runs_compareGuard_no compareSlots compareSlots_injective .lt saveProgram (haltProgram 39)
      next.value old.value r 1 (fun out => StreamFrame selectWrites out r ∧ WordBound S out ∧ BestWords (some old) out)
      hnew hold hflag run
    apply (result.mono (by omega)).post
    intro out hp
    simpa only [chosen,ite_eq_right improve] using hp

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem runs_select {n : Nat} (old : Option (Pick n)) (next : Pick n) (r : RegisterFile 39) (S : Nat)
    (size : WordBound S r) (positive : 1≤S) (paths : r 2=stateArray next.state)
    (value : r 25=List.replicate next.value true) (best : BestWords old r) :
    selectProgram.Runs (120*(S+1)) r (fun out => StreamFrame selectWrites out r ∧ WordBound S out ∧
      BestWords (some (chosen old next)) out) := by
  have continuation : (chooseProgram compareProgram saveProgram (wordStatus (r 34) == .nonempty)).Runs
      (100*(S+1)) r (fun out => StreamFrame selectWrites out r ∧ WordBound S out ∧
        BestWords (some (chosen old next)) out) := by
    cases old with
    | none =>
      have empty : r 34=[] := best
      have bit : (wordStatus (r 34) == WordTestState.nonempty)=false := by rw [empty]; decide
      rw [bit]
      have run := runs_save next r S size positive paths value
      exact MaxFlow.choose_no _ _ _ _ _ (by simpa only [chosen] using run.mono (show 30*(S+1)≤100*(S+1) by omega))
    | some old =>
      have bit : (wordStatus (r 34) == WordTestState.nonempty)=true := by rw [best.1]; decide
      rw [bit]
      exact MaxFlow.choose_yes _ _ _ _ _ (runs_compare old next r S size positive paths value best)
  obtain ⟨last,he,hp⟩ := continuation
  have test := eval_wordStatus (34 : Fin 40) r
  have whole := branch_eval (WordTest.program (34 : Fin 40))
    (fun q => chooseProgram compareProgram saveProgram (q == .nonempty))
    3 ⟨.read,r⟩ ⟨wordStatus (r 34),r⟩ (100*(S+1)) last test he
  have run : selectProgram.Runs (100*(S+1)+4) r (fun out => StreamFrame selectWrites out r ∧ WordBound S out ∧
      BestWords (some (chosen old next)) out) := by
    refine ⟨last.mapState (BranchState.second (wordStatus (r 34))),?_,hp⟩
    simpa only [selectProgram,WordProgram.branch,WordTest.program,WordConfig.mapState,
      show 3+100*(S+1)+1=100*(S+1)+4 by omega] using whole
  exact run.mono (by omega)

end QuartetApprox.MinCut.Word.Global
