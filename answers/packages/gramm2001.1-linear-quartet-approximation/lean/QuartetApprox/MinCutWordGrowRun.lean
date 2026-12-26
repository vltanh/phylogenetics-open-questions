module
public import QuartetApprox.MinCutWordGrowData
@[expose] public section
namespace QuartetApprox.MinCut.Word
open WordProgram

private theorem choose_yes {Q R : Type} (A : WordProgram 20 Q) (B : WordProgram 20 R)
    (fuel : Nat) (r : RegisterFile 20) (post : RegisterFile 20 → Prop)
    (he : A.Runs fuel r post) : (chooseProgram A B true).Runs fuel r post := by
  obtain ⟨final,he,hpost⟩ := he
  have hm := chooseProgram_eval_left A B true fuel ⟨A.start,r⟩
  rw [he,Option.map_some] at hm
  exact ⟨final.mapState .inl,by simpa only [chooseProgram,ite_true,WordConfig.mapState] using hm,hpost⟩

private theorem choose_no {Q R : Type} (A : WordProgram 20 Q) (B : WordProgram 20 R)
    (fuel : Nat) (r : RegisterFile 20) (post : RegisterFile 20 → Prop)
    (he : B.Runs fuel r post) : (chooseProgram A B false).Runs fuel r post := by
  obtain ⟨final,he,hpost⟩ := he
  have hm := chooseProgram_eval_right A B false fuel ⟨B.start,r⟩
  rw [he,Option.map_some] at hm
  exact ⟨final.mapState .inr,by simpa only [chooseProgram,Bool.false_eq_true,ite_false,WordConfig.mapState] using hm,hpost⟩

set_option maxHeartbeats 3000000 in
theorem runs_growTest {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (s : Fin n) (state : Flow.SearchState (Fin n)) (good : Flow.GoodSearch c f s state)
    (W S : Nat) (big : storageBound n W≤S) (r : RegisterFile 20) (size : WordBound S r)
    (paths : r 2=stateArray state)
    (found : sweepFound (Flow.nextEdge (List.finRange n) c f state) r) :
    growTestProgram.Runs (120*(S+1)+4) r (GrowPost c f state S r) := by
  have continuation : (chooseProgram PathAdvance.program (haltProgram 20)
      (wordStatus (r 14) == .nonempty)).Runs (120*(S+1)) r (GrowPost c f state S r) := by
    cases next : Flow.nextEdge (List.finRange n) c f state with
    | none =>
      have flag : r 14=[] := by
        simpa only [next,sweepFound,FoundCode,sweepLocal,
          show sweepSlots (14 : Fin 17)=(14 : Fin 21) by decide] using found
      have bit : (wordStatus (r 14) == WordTestState.nonempty)=false := by
        rw [wordStatus,if_pos flag]
        decide
      rw [bit]
      have halt : (haltProgram 20).Runs 1 r (GrowPost c f state S r) := by
        refine ⟨⟨(),r⟩,haltProgram_eval r,?_,size,?_,flag⟩
        · exact fun _ _ => rfl
        · simpa only [Flow.grow,next] using paths
      exact choose_no _ _ _ _ _ (halt.mono (by omega))
    | some e =>
      obtain ⟨x,y⟩ := e
      have code : r 14=[true] ∧ r 15=nodeWord x ∧ r 16=nodeWord y := by
        simpa only [next,sweepFound,FoundCode,sweepLocal,
          show sweepSlots (14 : Fin 17)=(14 : Fin 21) by decide,
          show sweepSlots (15 : Fin 17)=(15 : Fin 21) by decide,
          show sweepSlots (16 : Fin 17)=(16 : Fin 21) by decide] using found
      have bit : (wordStatus (r 14) == WordTestState.nonempty)=true := by
        rw [wordStatus,code.1]
        decide
      rw [bit]
      have bounds := advance_word_bounds c f s state good x y next W S big
      have run := PathAdvance.runs_program state x y r S size paths code.2.1 code.2.2 bounds.1 bounds.2
      have post : PathAdvance.program.Runs (120*(S+1)) r (GrowPost c f state S r) :=
        run.post (fun out he => by
          subst out
          refine ⟨?_,PathAdvance.output_bound state x y r S size paths bounds.1 bounds.2,?_,PathAdvance.output_flag state x y r⟩
          · intro j hj
            have outside : ∀ j : Fin 21,j∉growthWrites → j∉PathAdvance.writes := by decide
            exact PathAdvance.output_frame state x y r j (outside j hj)
          · simpa only [Flow.grow,next] using PathAdvance.output_paths state x y r)
      exact choose_yes _ _ _ _ _ post
  obtain ⟨final,he,hpost⟩ := continuation
  have test := eval_wordStatus (14 : Fin 21) r
  have whole := branch_eval (WordTest.program (14 : Fin 21))
    (fun q => chooseProgram PathAdvance.program (haltProgram 20) (q == .nonempty))
    3 ⟨.read,r⟩ ⟨wordStatus (r 14),r⟩ (120*(S+1)) final test he
  exact ⟨_,by simpa only [growTestProgram,WordProgram.branch,WordTest.program,WordConfig.mapState,
    show 3+120*(S+1)+1=120*(S+1)+4 by omega] using whole,hpost⟩

set_option maxHeartbeats 3000000 in
theorem runs_grow {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (W : Nat) (capacityBound : ∀ x y,c x y≤W) (skew : ∀ x y,f x y= -f y x)
    (bound : ∀ x y,f x y≤(c x y : Int)) (s : Fin n) (state : Flow.SearchState (Fin n))
    (good : Flow.GoodSearch c f s state) (r : RegisterFile 20) (S : Nat)
    (size : WordBound S r) (big : storageBound n W≤S)
    (hcap : r 0=capacityArray c) (hflow : r 1=flowArray W f) (hstate : r 2=stateArray state)
    (hW : r 5=List.replicate W true) (hn : r 17=List.replicate n true) (hfound : r 14=[]) :
    growProgram.Runs (700*(S+1)^3) r (GrowPost c f state S r) := by
  have basics := storageBound_basics n W
  have scan := runs_sweep c f W capacityBound skew bound s state good r S size
    (basics.2.1.trans big) (basics.2.2.trans big) (basics.1.trans big)
    hcap hflow hstate hW hn hfound
  have body : sweepProgram.Runs (500*(S+1)^3) r (fun current =>
      growTestProgram.Runs (120*(S+1)+4) current (GrowPost c f state S r)) :=
    scan.post (fun current post => by
      have currentPaths : current 2=stateArray state :=
        (post.1 2 (by decide)).trans hstate
      have after := runs_growTest c f s state good W S big current post.2.1 currentPaths post.2.2.1
      exact after.post (fun final h => by
        refine ⟨?_,h.2.1,h.2.2.1,h.2.2.2⟩
        intro j hj
        have outside : j∉streamMutable rowWrites rowsSlots 3 := by
          intro hmem
          exact hj (Finset.mem_insert_of_mem hmem)
        exact (h.1 j hj).trans (post.1 j outside)))
  have whole := runs_sequence sweepProgram growTestProgram (500*(S+1)^3) (120*(S+1)+4) r
    (GrowPost c f state S r) body
  have hp : 1≤(S+1)^2 := Nat.one_le_pow 2 (S+1) (by omega)
  have cube : S+1≤(S+1)^3 := by
    simpa only [Nat.one_mul,pow_succ] using Nat.mul_le_mul_right (S+1) hp
  exact whole.mono (by omega)

end QuartetApprox.MinCut.Word
