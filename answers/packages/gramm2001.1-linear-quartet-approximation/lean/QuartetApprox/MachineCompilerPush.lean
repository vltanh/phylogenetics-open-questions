module
public import QuartetApprox.MachineCompilerWords
@[expose] public section
namespace QuartetApprox.WordProgram
variable {K : Nat} {Q : Type}

/-- A push at any fixed register index preserves the prefix and suffix
registers and returns to the first register. The cost is independent of the
index and is measured in original tape moves. -/
theorem push_words (P : WordProgram K Q) (index : Fin (K+1)) (b : Bool) (next : Q)
    (before : List (List Bool)) (word : List Bool) (after : List (List Bool))
    (hi : index.val=before.length) (hlen : (before++word::after).length=K+1) (fuel : Nat) :
    P.tapeControl.run (2*(registerTape (before++word::after)).length+2+fuel)
      ⟨.normal (.seekPush (beforeRegisters index) index b next),[],
        (registerTape (before++word::after)).headD .blank,(registerTape (before++word::after)).tail⟩=
    P.tapeControl.run fuel ⟨.normal (.main next),[],
      (registerTape (before++(b::word)::after)).headD .blank,
      (registerTape (before++(b::word)::after)).tail⟩ := by
  have hb : before.length ≤ K+1 := by simp only [List.length_append,List.length_cons] at hlen; omega
  have hs : (word::after).length ≤ K+1 := by simp only [List.length_append] at hlen; omega
  have hnew : (before++(b::word)::after).length=K+1 := by
    simpa only [List.length_append,List.length_cons] using hlen
  let old := registerTape (before++word::after)
  let new := registerTape (before++(b::word)::after)
  let pre := registerTape before
  let suf := registerTape (word::after)
  let body := (shiftWrites (.bit b) suf).reverse++pre.reverse
  have hbefore : beforeRegisters index=⟨before.length,by omega⟩ := Fin.ext hi
  have hsuffix : suffixRegisters index=⟨(word::after).length,by omega⟩ := by
    apply Fin.ext
    dsimp only [suffixRegisters]
    simp only [List.length_append,List.length_cons] at hlen ⊢
    omega
  have hold : old=pre++suf := registerTape_append before (word::after)
  have hsize : new.length=old.length+1 := by
    dsimp [new,old]
    simp only [registerTape_append,registerTape,List.map_cons,List.cons_append,
      List.length_append,List.length_cons]
    omega
  have hrev : new.reverse=.blank::body := by
    dsimp only [new,body,suf,pre]
    rw [registerTape_append,List.reverse_append,pushed_register_reverse]
    simp only [List.cons_append,List.append_assoc]
  have hr := return_end P next (before++(b::word)::after) hnew body hrev 0 fuel
  simp only [List.replicate_zero] at hr
  have hh := shift_complete P next (word::after) (by simp) hs (.bit b) (new.length+1+fuel) pre.reverse
  have hstate : (StayControl.State.normal (.push (suffixRegisters index) (.bit b) next) : TapeState K Q)=
      .normal (.push ⟨(word::after).length,by omega⟩ (.bit b) next) :=
    congrArg (fun r => StayControl.State.normal (WordMachineState.push r (.bit b) next)) hsuffix
  rw [← hstate] at hh
  have hp := seekPush_complete P index b next before hb
    (suf.length+(new.length+1+fuel)) [] suf
  simp only [List.append_nil] at hp
  have hstart : (StayControl.State.normal (.seekPush (beforeRegisters index) index b next) : TapeState K Q)=
      .normal (.seekPush ⟨before.length,by omega⟩ index b next) :=
    congrArg (fun r => StayControl.State.normal (WordMachineState.seekPush r index b next)) hbefore
  rw [← hstart] at hp
  have htime : 2*old.length+2+fuel=pre.length+(suf.length+(new.length+1+fuel)) := by
    have ho : old.length=pre.length+suf.length := by rw [hold,List.length_append]
    omega
  have hall := hp.trans (hh.trans hr)
  change P.tapeControl.run (2*old.length+2+fuel)
    ⟨.normal (.seekPush (beforeRegisters index) index b next),[],old.headD .blank,old.tail⟩=_
  rw [htime,hold]
  exact hall

end QuartetApprox.WordProgram
