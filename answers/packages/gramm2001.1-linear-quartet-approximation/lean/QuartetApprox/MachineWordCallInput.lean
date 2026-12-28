module
public import QuartetApprox.MachineWordCallRun
@[expose] public section
namespace QuartetApprox.MachineCall
open WordProgram

theorem input_rest_eval (M : Machine) (here : Symbol) (word acc : List Bool) (fuel : Nat) :
    (program M).eval (3*word.length+1+fuel) ⟨.inputRest here,![word,[],[],acc]⟩=
      (program M).eval fuel ⟨.reverseRight here,
        ![[],[],[],(encodeSymbols (word.map Symbol.bit)).reverse++acc]⟩ := by
  induction word generalizing acc with
  | nil =>
    simp only [List.length_nil]
    rw [show 3*(0:Nat)+1+fuel=fuel+1 by omega]
    simp [eval,step,program]
  | cons b bs ih =>
    rw [show 3*(b::bs).length+1+fuel=(3*bs.length+1+fuel)+3 by simp; omega]
    have hs : (program M).eval ((3*bs.length+1+fuel)+3) ⟨.inputRest here,![(b::bs),[],[],acc]⟩=
        (program M).eval (3*bs.length+1+fuel)
          ⟨.inputRest here,![bs,[],[],symbolSecond (.bit b)::symbolFirst (.bit b)::acc]⟩ := by
      cases b <;> simp [eval,step,program,symbolFirst,symbolSecond]
    rw [hs,ih]
    simp only [List.map_cons,encodeSymbols_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append]

theorem reverse_right_eval (M : Machine) (here : Symbol) (word : List Bool) (fuel : Nat) :
    (program M).eval (2*word.length+1+fuel) ⟨.reverseRight here,![[],[],[],word]⟩=
      (program M).eval fuel ⟨.step 0 here,![[],[],word.reverse,[]]⟩ := by
  have h := reverse_eval (program M) (.reverseRight here) (.step 0 here)
    (.rightEmit here false) (.rightEmit here true) 3 2 (by decide) rfl rfl rfl word
    ![[],[],[],word] rfl fuel
  simpa [Function.update] using h

theorem initialRegisters_four (input : List Bool) :
    (initialRegisters input : RegisterFile 3)=![input,[],[],[]] := by
  funext i
  fin_cases i <;> simp [initialRegisters]

/-- The finite controller converts the literal bit input to the two tape
stacks. The current symbol is kept in its finite state. -/
theorem input_eval (M : Machine) (input : List Bool) (fuel : Nat) :
    (program M).eval (7*input.tail.length+6+fuel) ((program M).initialConfig input)=
      (program M).eval fuel
        ⟨.step 0 ((input.map Symbol.bit).headD .blank),
          registers [] (input.map Symbol.bit).tail⟩ := by
  have hstart : ∀ input : List Bool,∀ fuel,
      (program M).eval (4+fuel) ((program M).initialConfig input)=
        (program M).eval fuel
          ⟨.inputRest ((input.map Symbol.bit).headD .blank),![input.tail,[],[],[]]⟩ := by
    intro input fuel
    rw [Nat.add_comm 4 fuel]
    cases input with
    | nil => simp [initialConfig,initialRegisters_four,eval,step,program]
    | cons b bs => cases b <;> simp [initialConfig,initialRegisters_four,eval,step,program]
  rw [show 7*input.tail.length+6+fuel=4+(3*input.tail.length+1+
    (4*input.tail.length+1+fuel)) by omega,hstart,input_rest_eval]
  simp only [List.append_nil]
  rw [show 4*input.tail.length+1+fuel=
    2*((encodeSymbols (input.tail.map Symbol.bit)).reverse).length+1+fuel by simp; omega,
    reverse_right_eval]
  simp only [List.reverse_reverse]
  cases input <;> rfl

end QuartetApprox.MachineCall
