module
public import QuartetApprox.MachineWordArrayWriteDefs
@[expose] public section
namespace QuartetApprox.WordArrayWrite
open WordProgram

theorem copy_word_eval (word rest index new acc : List Bool) (fuel : Nat) :
    program.eval (4*word.length+2+fuel) ⟨.copyRead,![encodeWord word++rest,index,new,acc]⟩=
      program.eval fuel ⟨.check,![rest,index,new,(encodeWord word).reverse++acc]⟩ := by
  induction word generalizing acc with
  | nil =>
    simp only [List.length_nil]
    rw [show 4*(0:Nat)+2+fuel=fuel+2 by omega]
    simp [eval,step,program]
  | cons b bs ih =>
    rw [show 4*(b::bs).length+2+fuel=(4*bs.length+2+fuel)+4 by simp; omega]
    have hs : program.eval ((4*bs.length+2+fuel)+4)
          ⟨.copyRead,![encodeWord (b::bs)++rest,index,new,acc]⟩=
        program.eval (4*bs.length+2+fuel) ⟨.copyRead,![encodeWord bs++rest,index,new,b::true::acc]⟩ := by
      cases b <;> simp [eval,step,program]
    rw [hs,ih]
    simp only [encodeWord_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.cons_append,List.nil_append]

theorem skip_word_eval (word rest new acc : List Bool) (fuel : Nat) :
    program.eval (2*word.length+1+fuel) ⟨.skipRead,![encodeWord word++rest,[],new,acc]⟩=
      program.eval fuel ⟨.replacementRead,![rest,[],new,acc]⟩ := by
  induction word with
  | nil =>
    simp only [List.length_nil]
    rw [show 2*(0:Nat)+1+fuel=fuel+1 by omega]
    simp [eval,step,program]
  | cons b bs ih =>
    rw [show 2*(b::bs).length+1+fuel=(2*bs.length+1+fuel)+2 by simp; omega]
    have hs : program.eval ((2*bs.length+1+fuel)+2)
          ⟨.skipRead,![encodeWord (b::bs)++rest,[],new,acc]⟩=
        program.eval (2*bs.length+1+fuel) ⟨.skipRead,![encodeWord bs++rest,[],new,acc]⟩ := by
      cases b <;> simp [eval,step,program]
    exact hs.trans ih

theorem replacement_eval (new rest acc : List Bool) (fuel : Nat) :
    program.eval (3*new.length+2+fuel) ⟨.replacementRead,![rest,[],new,acc]⟩=
      program.eval fuel ⟨.copyRest,![rest,[],[],(encodeWord new).reverse++acc]⟩ := by
  induction new generalizing acc with
  | nil =>
    simp only [List.length_nil]
    rw [show 3*(0:Nat)+2+fuel=fuel+2 by omega]
    simp [eval,step,program]
  | cons b bs ih =>
    rw [show 3*(b::bs).length+2+fuel=(3*bs.length+2+fuel)+3 by simp; omega]
    have hs : program.eval ((3*bs.length+2+fuel)+3) ⟨.replacementRead,![rest,[],b::bs,acc]⟩=
        program.eval (3*bs.length+2+fuel) ⟨.replacementRead,![rest,[],bs,b::true::acc]⟩ := by
      cases b <;> simp [eval,step,program]
    rw [hs,ih]
    simp only [encodeWord_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.cons_append,List.nil_append]

theorem copy_rest_eval (rest acc : List Bool) (fuel : Nat) :
    program.eval (2*rest.length+1+fuel) ⟨.copyRest,![rest,[],[],acc]⟩=
      program.eval fuel ⟨.reverse,![[],[],[],rest.reverse++acc]⟩ := by
  have h := reverse_eval program .copyRest .reverse (.copyRestEmit false) (.copyRestEmit true)
    0 3 (by decide) rfl rfl rfl rest ![rest,[],[],acc] rfl fuel
  simpa [Function.update] using h

theorem reverse_eval (word : List Bool) (fuel : Nat) :
    program.eval (2*word.length+1+fuel) ⟨.reverse,![[],[],[],word]⟩=
      program.eval fuel ⟨.halt,![word.reverse,[],[],[]]⟩ := by
  have h := WordProgram.reverse_eval program .reverse .halt (.reverseEmit false) (.reverseEmit true)
    3 0 (by decide) rfl rfl rfl word ![[],[],[],word] rfl fuel
  simpa [Function.update] using h

theorem before_eval (before : List (List Bool)) (rest new acc : List Bool) (fuel : Nat) :
    program.eval (2*(encodeWords before).length+before.length+1+fuel)
        ⟨.check,![encodeWords before++rest,List.replicate before.length true,new,acc]⟩=
      program.eval fuel ⟨.skipRead,![rest,[],new,(encodeWords before).reverse++acc]⟩ := by
  induction before generalizing acc with
  | nil =>
    simp only [encodeWords_nil,List.length_nil,List.nil_append,List.replicate_zero]
    rw [show 2*(0:Nat)+0+1+fuel=fuel+1 by omega]
    simp [eval,step,program]
  | cons word words ih =>
    let restClock := 2*(encodeWords words).length+words.length+1+fuel
    rw [show 2*(encodeWords (word::words)).length+(word::words).length+1+fuel=
      1+(4*word.length+2+restClock) by simp [restClock]; omega]
    have hs : program.eval (1+(4*word.length+2+restClock))
          ⟨.check,![encodeWords (word::words)++rest,List.replicate (word::words).length true,new,acc]⟩=
        program.eval (4*word.length+2+restClock)
          ⟨.copyRead,![encodeWord word++(encodeWords words++rest),List.replicate words.length true,new,acc]⟩ := by
      rw [Nat.add_comm 1]
      simp [eval,step,program,List.replicate_succ,List.append_assoc]
    rw [hs,copy_word_eval,ih]
    simp only [encodeWords_cons,List.reverse_append,List.append_assoc]

end QuartetApprox.WordArrayWrite
