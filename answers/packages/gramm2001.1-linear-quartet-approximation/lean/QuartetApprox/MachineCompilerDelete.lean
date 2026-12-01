module
public import QuartetApprox.MachineCompilerPush
@[expose] public section
namespace QuartetApprox.WordProgram
variable {K : Nat} {Q : Type}

/-- Nonempty register pop follows its observed bit branch, shifts only the
selected suffix, and restores the original head position. -/
theorem pop_words (P : WordProgram K Q) (index : Fin (K+1)) (empty zero one : Q)
    (before : List (List Bool)) (b : Bool) (word : List Bool) (after : List (List Bool))
    (hi : index.val=before.length) (hlen : (before++word::after).length=K+1) (fuel : Nat) :
    P.tapeControl.run ((registerTape before).length+
      (3*(registerTape (word::after)).length+((registerTape (before++word::after)).length+1+fuel)+1))
      ⟨.normal (.seekPop (beforeRegisters index) index empty zero one),[],
        (registerTape (before++(b::word)::after)).headD .blank,
        (registerTape (before++(b::word)::after)).tail⟩=
    P.tapeControl.run fuel ⟨.normal (.main (if b then one else zero)),[],
      (registerTape (before++word::after)).headD .blank,(registerTape (before++word::after)).tail⟩ := by
  have hb : before.length ≤ K+1 := by simp only [List.length_append,List.length_cons] at hlen; omega
  have hs : (word::after).length ≤ K+1 := by simp only [List.length_append] at hlen; omega
  let next := if b then one else zero
  let old := registerTape (before++(b::word)::after)
  let new := registerTape (before++word::after)
  let pre := registerTape before
  let suf := registerTape (word::after)
  let body := (registerBody (word::after)).reverse++pre.reverse
  have hbefore : beforeRegisters index=⟨before.length,by omega⟩ := Fin.ext hi
  have hsuffix : suffixRegisters index=⟨(word::after).length,by omega⟩ := by
    apply Fin.ext
    dsimp only [suffixRegisters]
    simp only [List.length_append,List.length_cons] at hlen ⊢
    omega
  have hold : old=pre++Symbol.bit b::suf := by
    dsimp only [old,pre,suf]
    rw [registerTape_append]
    rfl
  have hrev : new.reverse=Symbol.blank::body := by
    dsimp only [new,body,pre]
    rw [registerTape_append,← registerBody_append_blank (word::after) (by simp),
      List.reverse_append,List.reverse_append]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,List.append_assoc]
  have hr := return_end P next (before++word::after) hlen body hrev 1 fuel
  simp only [List.replicate_succ,List.replicate_zero] at hr
  have hh := pop_complete P next (word::after) (by simp) hs (new.length+1+fuel) pre.reverse
  have hstate : (StayControl.State.normal (.pull (suffixRegisters index) next) : TapeState K Q)=
      .normal (.pull ⟨(word::after).length,by omega⟩ next) :=
    congrArg (fun r => StayControl.State.normal (WordMachineState.pull r next)) hsuffix
  rw [← hstate] at hh
  have ht : P.tapeControl.transition (.normal (.pop index empty zero one)) (.bit b)=
      some (.normal (.pull (suffixRegisters index) next),Symbol.blank,true) := rfl
  have hread := FiniteControl.move_right P.tapeControl (3*suf.length+(new.length+1+fuel))
    (.normal (.pop index empty zero one)) (.normal (.pull (suffixRegisters index) next))
    pre.reverse (.bit b) .blank suf ht
  have hpop := hread.trans (hh.trans hr)
  have hp := seekPop_complete P index empty zero one before hb
    (3*suf.length+(new.length+1+fuel)+1) [] (.bit b::suf)
  simp only [List.append_nil,List.headD_cons,List.tail_cons] at hp
  have hstart : (StayControl.State.normal (.seekPop (beforeRegisters index) index empty zero one) : TapeState K Q)=
      .normal (.seekPop ⟨before.length,by omega⟩ index empty zero one) :=
    congrArg (fun r => StayControl.State.normal (WordMachineState.seekPop r index empty zero one)) hbefore
  rw [← hstart] at hp
  have hall := hp.trans hpop
  change P.tapeControl.run (pre.length+(3*suf.length+(new.length+1+fuel)+1))
    ⟨.normal (.seekPop (beforeRegisters index) index empty zero one),[],old.headD .blank,old.tail⟩=_
  rw [hold]
  exact hall

/-- Empty pop takes the empty branch while preserving every register. The
head is returned across the prefix using a finite separator count. -/
theorem pop_empty_words (P : WordProgram K Q) (index : Fin (K+1)) (empty zero one : Q)
    (before after : List (List Bool)) (hi : index.val=before.length)
    (bound : before.length ≤ K+1) (fuel : Nat) :
    P.tapeControl.run (2*(registerTape before).length+2+fuel)
      ⟨.normal (.seekPop (beforeRegisters index) index empty zero one),[],
        (registerTape (before++[]::after)).headD .blank,(registerTape (before++[]::after)).tail⟩=
    P.tapeControl.run fuel ⟨.normal (.main empty),[],
      (registerTape (before++[]::after)).headD .blank,(registerTape (before++[]::after)).tail⟩ := by
  let pre := registerTape before
  let suf := registerTape after
  have hbefore : beforeRegisters index=⟨before.length,by omega⟩ := Fin.ext hi
  have hr := return_prefix P empty before bound fuel (.blank::suf)
  have hstate : (StayControl.State.normal (.rewind (beforeRegisters index) empty) : TapeState K Q)=
      .normal (.rewind ⟨before.length,by omega⟩ empty) :=
    congrArg (fun r => StayControl.State.normal (WordMachineState.rewind r empty)) hbefore
  rw [← hstate] at hr
  have ht : P.tapeControl.transition (.normal (.pop index empty zero one)) .blank=
      some (.normal (.rewind (beforeRegisters index) empty),.blank,false) := rfl
  have hread := FiniteControl.move_left P.tapeControl (pre.length+1+fuel)
    (.normal (.pop index empty zero one)) (.normal (.rewind (beforeRegisters index) empty))
    pre.reverse .blank .blank suf ht
  have hpop := hread.trans hr
  have hp := seekPop_complete P index empty zero one before bound (pre.length+1+fuel+1) [] (.blank::suf)
  simp only [List.append_nil,List.headD_cons,List.tail_cons] at hp
  have hstart : (StayControl.State.normal (.seekPop (beforeRegisters index) index empty zero one) : TapeState K Q)=
      .normal (.seekPop ⟨before.length,by omega⟩ index empty zero one) :=
    congrArg (fun r => StayControl.State.normal (WordMachineState.seekPop r index empty zero one)) hbefore
  rw [← hstart] at hp
  have hall := hp.trans hpop
  have htime : 2*pre.length+2+fuel=pre.length+(pre.length+1+fuel+1) := by omega
  change P.tapeControl.run (2*pre.length+2+fuel) _=_
  rw [htime]
  simpa only [registerTape_append,registerTape,List.map_nil,List.nil_append] using hall

end QuartetApprox.WordProgram
