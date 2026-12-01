module
public import QuartetApprox.MinCutWordMaxFlowCode
@[expose] public section
namespace QuartetApprox.MinCut.Word.MaxFlow
open WordProgram

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem runs_react {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (W S value : Nat) (capacityBound : ∀ x y,c x y≤W) (skew : ∀ x y,f x y= -f y x)
    (bound : ∀ x y,f x y≤(c x y : Int)) (s t : Fin n) (r : RegisterFile 31)
    (size : WordBound S r) (big : storageBound n W≤S) (countBound : value+1≤S)
    (matrix : r 1=flowArray W f) (count : r 25=List.replicate value true)
    (flag : r 14=[]) (live : r 26=[])
    (paths : r 2=stateArray (Flow.reached (List.finRange n) c f s))
    (read : r 11=stateWord (Flow.reached (List.finRange n) c f s) t) :
    react.Runs (1100*(S+1)^2+4) r (fun out => StreamFrame attemptWrites out r ∧ WordBound S out ∧
      Code W (Flow.attempt (List.finRange n) c s t ⟨f,value,none⟩) out) := by
  let state := Flow.reached (List.finRange n) c f s
  have localRead : r 11=stateWord state t := read
  have good : Flow.GoodSearch c f s state := Flow.reached_good (List.finRange n) c f s
  have continuation : (chooseProgram augmented finish (wordStatus (r 11) == .nonempty)).Runs
      (1100*(S+1)^2) r (fun out => StreamFrame attemptWrites out r ∧ WordBound S out ∧
        Code W (Flow.attempt (List.finRange n) c s t ⟨f,value,none⟩) out) := by
    cases ht : state t with
    | none =>
      have empty : r 11=[] := by simpa only [stateWord,ht] using localRead
      have bit : (wordStatus (r 11) == WordTestState.nonempty)=false := by rw [empty]; decide
      rw [bit]
      let out := Function.update r (26 : Fin 32) (true::r 26)
      have he := WordPush.eval_push (26 : Fin 32) true r
      have next : Flow.attempt (List.finRange n) c s t ⟨f,value,none⟩=⟨f,value,some state⟩ := by
        simp only [Flow.attempt,show Flow.reached (List.finRange n) c f s=state from rfl,ht]
      have result : finish.Runs 2 r (fun out => StreamFrame attemptWrites out r ∧ WordBound S out ∧
          Code W (Flow.attempt (List.finRange n) c s t ⟨f,value,none⟩) out) := by
        refine ⟨⟨true,out⟩,he,?_,?_,?_⟩
        · intro j hj
          have hn : j≠26 := by intro heq; subst j; exact hj (by decide)
          exact Function.update_of_ne hn _ _
        · exact size.update S r 26 (true::r 26) (by simp [live]; omega)
        · rw [next]
          simpa only [Code,out,Function.update_self,Function.update_of_ne (show (1 : Fin 32)≠26 by decide),
            Function.update_of_ne (show (25 : Fin 32)≠26 by decide),
            Function.update_of_ne (show (14 : Fin 32)≠26 by decide),
            Function.update_of_ne (show (2 : Fin 32)≠26 by decide),live] using
            And.intro matrix (And.intro count (And.intro flag (And.intro (show [true]=[true] from rfl) paths)))
      exact choose_no _ _ _ _ _ (result.mono (by nlinarith))
    | some p =>
      have nonempty : stateWord state t≠[] := by
        intro h
        have hn := (stateWord_empty_iff c f s state good t).mp h
        simp [ht] at hn
      have bit : (wordStatus (r 11) == WordTestState.nonempty)=true := by
        rw [localRead,wordStatus,ite_eq_right nonempty]
        decide
      rw [bit]
      have path : Flow.ResidualPath c f s t p := good.1 t p ht
      have source : r (augmentSlots 11)=pathWord p := by
        simpa only [augmentSlots,Matrix.cons_val,stateWord,ht] using localRead
      obtain ⟨first,he,hp⟩ := AugmentPath.program_runs_saved augmentSlots augmentSlots_injective
        c f W S capacityBound skew bound s t p path big r (fun i => size _)
        (by simpa [augmentSlots] using matrix) source
      have firstBound : WordBound S first.registers := InitializeRepeat.framed_bound augmentSlots
        r first.registers S size hp.2.2.1 hp.2.2.2
      have fixed : ∀ j : Fin 32,j∈({2,14,25,26} : Finset (Fin 32)) → first.registers j=r j := by
        intro j hj
        have hout : ∀ j : Fin 32,j∈({2,14,25,26} : Finset (Fin 32)) → (¬∃ i,augmentSlots i=j) := by decide
        exact hp.2.2.2 j (hout j hj)
      have firstCount : first.registers 25=List.replicate value true := (fixed 25 (by decide)).trans count
      let out := Function.update first.registers (25 : Fin 32) (true::first.registers 25)
      have push := WordPush.eval_push (25 : Fin 32) true first.registers
      have hall := sequence_eval augment increase _ _ _ _ _ he push
      have next : Flow.attempt (List.finRange n) c s t ⟨f,value,none⟩=⟨Flow.augment f p,value+1,none⟩ := by
        simp only [Flow.attempt,show Flow.reached (List.finRange n) c f s=state from rfl,ht]
      have result : augmented.Runs (1000*(S+1)^2+2+1) r
          (fun out => StreamFrame attemptWrites out r ∧ WordBound S out ∧
            Code W (Flow.attempt (List.finRange n) c s t ⟨f,value,none⟩) out) := by
        refine ⟨⟨.second true,out⟩,?_,?_,?_,?_⟩
        · simpa only [augmented,augment,increase,WordProgram.sequence,WordConfig.mapState,out] using hall
        · intro j hj
          have outside : ∀ j : Fin 32,j∉attemptWrites → j≠25 ∧ (¬∃ i,augmentSlots i=j) := by decide
          have hout := outside j hj
          exact (Function.update_of_ne hout.1 _ _).trans (hp.2.2.2 j hout.2)
        · exact firstBound.update S first.registers 25 (true::first.registers 25)
            (by simpa only [firstCount,List.length_cons,List.length_replicate] using countBound)
        · rw [next]
          refine ⟨?_,?_,?_,?_⟩
          · simpa only [out,Function.update_of_ne (show (1 : Fin 32)≠25 by decide),
              show augmentSlots 0=(1 : Fin 32) by decide] using hp.1
          · simp only [out,Function.update_self,firstCount,List.replicate_succ]
          · change out 14=[]
            simpa only [out,Function.update_of_ne (show (14 : Fin 32)≠25 by decide)] using
              (fixed 14 (by decide)).trans flag
          · change out 26=[]
            simpa only [out,Function.update_of_ne (show (26 : Fin 32)≠25 by decide)] using
              (fixed 26 (by decide)).trans live
      exact choose_yes _ _ _ _ _ (result.mono (by nlinarith))
  obtain ⟨final,he,hp⟩ := continuation
  have test := eval_wordStatus (11 : Fin 32) r
  have whole := branch_eval (WordTest.program (11 : Fin 32))
    (fun q => chooseProgram augmented finish (q == .nonempty))
    3 ⟨.read,r⟩ ⟨wordStatus (r 11),r⟩ (1100*(S+1)^2) final test he
  refine ⟨final.mapState (BranchState.second (wordStatus (r 11))),?_,hp⟩
  simpa only [react,WordProgram.branch,WordTest.program,WordConfig.mapState,
    show 3+1100*(S+1)^2+1=1100*(S+1)^2+4 by omega] using whole

end QuartetApprox.MinCut.Word.MaxFlow
