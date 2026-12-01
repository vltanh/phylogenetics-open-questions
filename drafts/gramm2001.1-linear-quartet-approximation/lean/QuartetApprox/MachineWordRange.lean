module
public import QuartetApprox.MachineWordBounds
@[expose] public section
namespace QuartetApprox.WordProgram
variable {K : Nat} {Q : Type}

def clearProgram (i : Fin (K+1)) : WordProgram K Bool where
  start := false
  code q := if q then .halt else .pop i true false false

theorem eval_clearProgram (i : Fin (K+1)) (r : RegisterFile K) :
    (clearProgram i).eval ((r i).length+2) ⟨false,r⟩=
      some ⟨true,Function.update r i []⟩ := by
  have h := clear_eval (clearProgram i) false true i rfl (r i) r rfl 1
  simpa only [show (r i).length+2=(r i).length+1+1 by omega,eval,step,clearProgram,ite_true] using h

def incrementProgram (i : Fin (K+1)) : WordProgram K Bool where
  start := false
  code q := if q then .halt else .push i true true

theorem eval_incrementProgram (i : Fin (K+1)) (r : RegisterFile K) :
    (incrementProgram i).eval 2 ⟨false,r⟩=
      some ⟨true,Function.update r i (true::r i)⟩ := rfl

def rangeBody (P : WordProgram K Q) (index : Fin (K+1)) := sequence P (incrementProgram index)

theorem rangeBody_eval (P : WordProgram K Q) (index : Fin (K+1))
    (fuel : Nat) (r : RegisterFile K) (final : WordConfig K Q)
    (he : P.eval fuel ⟨P.start,r⟩=some final) :
    (rangeBody P index).eval (fuel+3) ⟨(rangeBody P index).start,r⟩=
      some ⟨.second true,Function.update final.registers index (true::final.registers index)⟩ := by
  have hi := eval_incrementProgram index final.registers
  exact sequence_eval P (incrementProgram index) fuel _ _ 2 _ he hi

/-- Execute a concrete body at indices0,...,n−1. Both the current index
and the remaining iteration count are ordinary unary word registers. -/
def rangeLoop (P : WordProgram K Q) (counter index : Fin (K+1)) :=
  (rangeBody P index).boundedLoop counter

theorem rangeLoop_eval (P : WordProgram K Q) (counter index : Fin (K+1))
    (hci : counter≠index) (n bodyClock : Nat) (invariant : Nat → RegisterFile K → Prop)
    (hbody : ∀ remaining current r,
      r counter=List.replicate (remaining+1) true →
      r index=List.replicate current true → current+(remaining+1)=n → invariant current r →
      ∃ final : WordConfig K Q,
        P.eval bodyClock ⟨P.start,Function.update r counter (List.replicate remaining true)⟩=some final ∧
        final.registers index=List.replicate current true ∧
        final.registers counter=List.replicate remaining true ∧
        invariant (current+1) (Function.update final.registers index (true::final.registers index)))
    (r : RegisterFile K) (hr : r counter=List.replicate n true) (hi : r index=[])
    (hinv : invariant 0 r) :
    ∃ final : RegisterFile K,invariant n final ∧ final index=List.replicate n true ∧ final counter=[] ∧
      (rangeLoop P counter index).eval (n*(bodyClock+5)+2) ⟨.check,r⟩=some ⟨.halt,final⟩ := by
  let loopInvariant : Nat → RegisterFile K → Prop := fun remaining r =>
    ∃ current,current+remaining=n ∧ r index=List.replicate current true ∧ invariant current r
  have hloop : ∀ remaining r,loopInvariant (remaining+1) r →
      r counter=List.replicate (remaining+1) true →
      ∃ final : WordConfig K (SequenceState Q Bool),
        (rangeBody P index).eval (bodyClock+3)
          ⟨(rangeBody P index).start,Function.update r counter (List.replicate remaining true)⟩=some final ∧
        final.registers counter=List.replicate remaining true ∧ loopInvariant remaining final.registers := by
    intro remaining r hI hcounter
    obtain ⟨current,hcount,hindex,hI⟩ := hI
    obtain ⟨final,he,hfi,hfc,hnext⟩ := hbody remaining current r hcounter hindex hcount hI
    refine ⟨⟨.second true,Function.update final.registers index (true::final.registers index)⟩,
      rangeBody_eval P index bodyClock _ final he,?_,?_⟩
    · simpa only [Function.update_of_ne hci] using hfc
    · refine ⟨current+1,by omega,?_,hnext⟩
      simp only [Function.update_self,hfi,List.replicate_succ]
  have hstart : loopInvariant n r := ⟨0,by omega,by simpa only [List.replicate_zero] using hi,hinv⟩
  obtain ⟨final,hfinal,hzero,he⟩ := repeat_eval (rangeBody P index) counter (bodyClock+3)
    loopInvariant hloop n r hstart hr
  obtain ⟨current,hcurrent,hindex,hI⟩ := hfinal
  have hc : current=n := by omega
  subst current
  refine ⟨final,hI,hindex,hzero,?_⟩
  simpa only [rangeLoop,show bodyClock+3+2=bodyClock+5 by omega] using he

end QuartetApprox.WordProgram
