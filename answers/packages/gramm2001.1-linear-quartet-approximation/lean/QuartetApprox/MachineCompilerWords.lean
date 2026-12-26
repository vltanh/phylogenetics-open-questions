module
public import QuartetApprox.MachineCompilerSeek
@[expose] public section
namespace QuartetApprox.WordProgram
variable {K : Nat} {Q : Type}

/-- A completed full-file shift reaches the continuation from its final
separator. Both implicit boundary blanks and trailing blanks are normalized. -/
theorem return_end (P : WordProgram K Q) (next : Q) (words : List (List Bool))
    (hlen : words.length=K+1) (body : List Symbol)
    (hrev : (registerTape words).reverse=Symbol.blank::body) (padding fuel : Nat) :
    P.tapeControl.run ((registerTape words).length+1+fuel)
      ⟨.normal (.rewind (totalRegisters K) next),body,Symbol.blank,List.replicate padding Symbol.blank⟩=
    P.tapeControl.run fuel ⟨.normal (.main next),[],(registerTape words).headD Symbol.blank,
      (registerTape words).tail⟩ := by
  have bound : words.length ≤ K+1 := by omega
  have hcount : totalRegisters K=⟨words.length,by omega⟩ := by
    apply Fin.ext
    simpa only [totalRegisters] using hlen.symm
  have hstate : (StayControl.State.normal (.rewind (totalRegisters K) next) : TapeState K Q)=
      .normal (.rewind ⟨words.length,by omega⟩ next) :=
    congrArg (fun r => StayControl.State.normal (WordMachineState.rewind r next)) hcount
  have hr := return_complete P next words bound fuel [] (List.replicate padding Symbol.blank)
  rw [hrev] at hr
  simp only [List.cons_append,List.headD_cons,List.tail_cons] at hr
  rw [← hstate] at hr
  have hp := FiniteControl.left_blank_padding P.tapeControl ((registerTape words).length+1+fuel)
    (.normal (.rewind (totalRegisters K) next)) body Symbol.blank (List.replicate padding Symbol.blank) 1
  simp only [List.replicate_succ,List.replicate_zero] at hp
  have hn : registerTape words≠[] := by
    intro h
    rw [h,List.reverse_nil] at hrev
    cases hrev
  have hout : P.tapeControl.run fuel
      ⟨.normal (.main next),[Symbol.blank],
        (registerTape words++List.replicate padding Symbol.blank).headD Symbol.blank,
        (registerTape words++List.replicate padding Symbol.blank).tail⟩=
    P.tapeControl.run fuel ⟨.normal (.main next),[],(registerTape words).headD Symbol.blank,
      (registerTape words).tail⟩ := by
    have hl := FiniteControl.left_blank_padding P.tapeControl fuel (.normal (.main next)) []
      ((registerTape words++List.replicate padding Symbol.blank).headD Symbol.blank)
      ((registerTape words++List.replicate padding Symbol.blank).tail) 1
    have ht := FiniteControl.right_word_padding P.tapeControl fuel (.normal (.main next)) []
      (registerTape words) hn padding
    simp only [List.nil_append,List.replicate_succ,List.replicate_zero] at hl
    exact hl.trans ht
  exact hp.symm.trans (hr.trans hout)

/-- Returning across a prefix uses the implicit blank before register zero.
This includes a zero-register prefix and preserves the untouched suffix. -/
theorem return_prefix (P : WordProgram K Q) (next : Q) (words : List (List Bool))
    (bound : words.length ≤ K+1) (fuel : Nat) (right : List Symbol) :
    P.tapeControl.run ((registerTape words).length+1+fuel)
      ⟨.normal (.rewind ⟨words.length,by omega⟩ next),(registerTape words).reverse.tail,
        (registerTape words).reverse.headD Symbol.blank,right⟩=
    P.tapeControl.run fuel ⟨.normal (.main next),[],(registerTape words++right).headD Symbol.blank,
      (registerTape words++right).tail⟩ := by
  have hr := return_complete P next words bound fuel [] right
  have hout := FiniteControl.left_blank_padding P.tapeControl fuel (.normal (.main next)) []
    ((registerTape words++right).headD Symbol.blank) ((registerTape words++right).tail) 1
  simp only [List.nil_append,List.replicate_succ,List.replicate_zero] at hout
  cases h : (registerTape words).reverse with
  | nil =>
    simpa only [h,List.nil_append,List.headD_nil,List.tail_nil,List.headD_cons,List.tail_cons] using hr.trans hout
  | cons a as =>
    simp only [h,List.cons_append,List.headD_cons,List.tail_cons] at hr ⊢
    have hp := FiniteControl.left_blank_padding P.tapeControl ((registerTape words).length+1+fuel)
      (.normal (.rewind ⟨words.length,by omega⟩ next)) as a right 1
    simp only [List.replicate_succ,List.replicate_zero] at hp
    exact hp.symm.trans (hr.trans hout)

end QuartetApprox.WordProgram
