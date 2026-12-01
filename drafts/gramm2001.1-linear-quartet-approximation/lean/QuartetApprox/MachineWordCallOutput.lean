module
public import QuartetApprox.MachineWordCallSteps
@[expose] public section
namespace QuartetApprox.MachineCall
open WordProgram

theorem extract_blank_eval (M : Machine) (fuel : Nat) (r : RegisterFile 3) :
    (program M).eval fuel ⟨.extract .blank,r⟩=
      (program M).eval fuel ⟨.output,r⟩ := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    cases hr : r 3 <;> simp [eval,step,program,extractInstruction,outputInstruction,hr]

/-- Extraction stops at the first original blank, rather than interpreting
the complete stored right stack as output. -/
theorem extract_eval (M : Machine) (left right : List Symbol) (here : Symbol)
    (acc : List Bool) :
    ∃ cost : Nat, cost ≤ 3*(right.length+1) ∧ ∃ rest : List Symbol,
      rest.length ≤ right.length ∧ ∀ fuel,
      (program M).eval (cost+fuel) ⟨.extract here,![[],encodeSymbols left,encodeSymbols right,acc]⟩=
      (program M).eval fuel ⟨.output,
        ![[],encodeSymbols left,encodeSymbols rest,(bits (here::right)).reverse++acc]⟩ := by
  induction right generalizing here acc with
  | nil =>
    cases here with
    | blank =>
      refine ⟨0,by omega,[],by simp,?_⟩
      intro fuel
      simpa only [Nat.zero_add,bits,List.reverse_nil,List.nil_append] using extract_blank_eval M fuel _
    | bit b =>
      refine ⟨2,by simp,[],by simp,?_⟩
      intro fuel
      rw [Nat.add_comm 2 fuel]
      simp [eval,step,program,extractInstruction,bits]
  | cons s ss ih =>
    cases here with
    | blank =>
      refine ⟨0,by omega,s::ss,by simp,?_⟩
      intro fuel
      simpa only [Nat.zero_add,bits,List.reverse_nil,List.nil_append] using extract_blank_eval M fuel _
    | bit b =>
      obtain ⟨cost,hcost,rest,hrest,he⟩ := ih s (b::acc)
      refine ⟨3+cost,by simp only [List.length_cons]; omega,rest,by simp only [List.length_cons]; omega,?_⟩
      intro fuel
      rw [show 3+cost+fuel=(cost+fuel)+3 by omega]
      have hstep : (program M).eval ((cost+fuel)+3)
          ⟨.extract (.bit b),![[],encodeSymbols left,encodeSymbols (s::ss),acc]⟩=
          (program M).eval (cost+fuel) ⟨.extract s,![[],encodeSymbols left,encodeSymbols ss,b::acc]⟩ := by
        cases s with
        | blank => simp [eval,step,program,extractInstruction,symbolFirst,symbolSecond,decodeSymbol]
        | bit v => cases v <;> simp [eval,step,program,extractInstruction,symbolFirst,symbolSecond,decodeSymbol]
      rw [hstep,he]
      simp only [bits,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem output_eval (M : Machine) (left right : List Symbol) (word : List Bool) (fuel : Nat) :
    (program M).eval (2*word.length+1+fuel)
        ⟨.output,![[],encodeSymbols left,encodeSymbols right,word]⟩=
      (program M).eval fuel ⟨.clearLeftAfter,![word.reverse,encodeSymbols left,encodeSymbols right,[]]⟩ := by
  have h := reverse_eval (program M) .output .clearLeftAfter (.outputEmit false) (.outputEmit true)
    3 0 (by decide) rfl rfl rfl word ![[],encodeSymbols left,encodeSymbols right,word] rfl fuel
  simpa [Function.update] using h

theorem cleanup_eval (M : Machine) (left right : List Symbol) (out : List Bool) (fuel : Nat) :
    (program M).eval (2*left.length+2*right.length+2+fuel)
        ⟨.clearLeftAfter,![out,encodeSymbols left,encodeSymbols right,[]]⟩=
      (program M).eval fuel ⟨.halt,initialRegisters out⟩ := by
  have hleft := clear_eval (program M) .clearLeftAfter .clearRightAfter 1 rfl
    (encodeSymbols left) ![out,encodeSymbols left,encodeSymbols right,[]] rfl
    ((encodeSymbols right).length+1+fuel)
  have hright := clear_eval (program M) .clearRightAfter .halt 2 rfl
    (encodeSymbols right) ![out,[],encodeSymbols right,[]] rfl fuel
  have he : (![out,[],[],[]] : RegisterFile 3)=initialRegisters out := by
    funext i
    fin_cases i <;> simp [initialRegisters]
  calc
    _ = (program M).eval (2*right.length+1+fuel)
        ⟨.clearRightAfter,![out,[],encodeSymbols right,[]]⟩ := by
      have hclock : (encodeSymbols left).length+1+((encodeSymbols right).length+1+fuel)=
          2*left.length+2*right.length+2+fuel := by simp; omega
      rw [hclock] at hleft
      simpa [Function.update] using hleft
    _ = (program M).eval fuel ⟨.halt,![out,[],[],[]]⟩ := by
      simpa [Function.update] using hright
    _ = _ := by rw [he]

@[simp] theorem bits_length (xs : List Symbol) : (bits xs).length ≤ xs.length := by
  induction xs with
  | nil => rfl
  | cons s ss ih => cases s <;> simp only [bits,List.length_nil,List.length_cons] <;> omega

/-- A halting original configuration returns its original output and clears
all three work registers, with an explicit linear word-instruction bound. -/
theorem halt_eval (M : Machine) (q : Fin (M.states+1)) (left right : List Symbol)
    (here : Symbol) (ht : M.transition q here=none) :
    ∃ cost : Nat, cost ≤ 10*(left.length+right.length+3) ∧
      (program M).eval cost ⟨.step q here,registers left right⟩=
        some ⟨.halt,initialRegisters (bits (here::right))⟩ := by
  obtain ⟨cost,hcost,rest,hrest,he⟩ := extract_eval M left right here []
  let word := (bits (here::right)).reverse
  let last := 2*left.length+2*rest.length+2
  refine ⟨cost+(2*word.length+1)+(last+1),?_,?_⟩
  · have hb := bits_length (here::right)
    simp only [List.length_cons] at hb
    dsimp only [word,last]
    simp only [List.length_reverse]
    omega
  · have hs : ∀ fuel,(program M).eval fuel ⟨.step q here,registers left right⟩=
        (program M).eval fuel ⟨.extract here,![[],encodeSymbols left,encodeSymbols right,[]]⟩ := by
      intro fuel
      cases fuel with
      | zero => rfl
      | succ fuel =>
        cases here <;> simp [eval,step,program,ht,registers,extractInstruction,outputInstruction]
    rw [hs,show cost+(2*word.length+1)+(last+1)=cost+((2*word.length+1)+(last+1)) by omega,he]
    simp only [List.append_nil]
    rw [output_eval]
    dsimp only [word,last]
    simp only [List.reverse_reverse]
    rw [cleanup_eval]
    rfl

end QuartetApprox.MachineCall
