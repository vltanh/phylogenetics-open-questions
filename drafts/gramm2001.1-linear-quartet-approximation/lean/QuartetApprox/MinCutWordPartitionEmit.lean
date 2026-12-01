module
public import QuartetApprox.MinCutWordWrite
public import QuartetApprox.MinCutWordGate
public import QuartetApprox.MachineWordRangeFold
@[expose] public section
namespace QuartetApprox.MinCut.Word.PartitionEmit
open WordProgram
variable {K : Nat}

def writeSlots (slot : Fin 3 → Fin (K+1)) : Fin 2 → Fin (K+1) := fun i => slot (![0,1] i)
def moveSlots (slot : Fin 3 → Fin (K+1)) : Fin 2 → Fin (K+1) := fun i => slot (![1,2] i)
theorem write_injective (slot : Fin 3 → Fin (K+1)) (hi : Function.Injective slot) :
    Function.Injective (writeSlots slot) := by apply hi.comp; decide
theorem move_injective (slot : Fin 3 → Fin (K+1)) (hi : Function.Injective slot) :
    Function.Injective (moveSlots slot) := by apply hi.comp; decide

/-- Consume the reversed literal record, encode it, and append its code to
an accumulator kept in reverse order. No record or membership oracle is used. -/
def program (slot : Fin 3 → Fin (K+1)) := sequence (clearProgram (slot 1))
  (sequence (prependProgram (writeSlots slot)) (addProgram (moveSlots slot)))

def output (slot : Fin 3 → Fin (K+1)) (word acc : List Bool) (r : RegisterFile K) :=
  Function.update (Function.update (Function.update r (slot 0) []) (slot 1) [])
    (slot 2) ((encodeWord word).reverse++acc)

theorem program_runs (slot : Fin 3 → Fin (K+1)) (hi : Function.Injective slot)
    (word acc : List Bool) (S : Nat) (r : RegisterFile K) (small : WordBound S r)
    (source : r (slot 0)=word.reverse) (dest : r (slot 2)=acc)
    (room : (encodeWord word).length+acc.length≤S) :
    (program slot).Runs (12*(S+1)) r (fun final => final=output slot word acc r ∧ WordBound S final) := by
  let r1 := Function.update r (slot 1) []
  let r2 := prepended (writeSlots slot) word [] r1
  have h1 := eval_clearProgram (slot 1) r
  have h2 := eval_prepend (writeSlots slot) (write_injective slot hi) word [] r1
    (by simpa [writeSlots,r1,hi.eq_iff] using source) (by simp [writeSlots,r1])
  have h3 := eval_move (moveSlots slot) (move_injective slot hi) (encodeWord word) acc r2
    (by simp [r2,prepended,writeSlots,moveSlots])
    (by simpa [r2,prepended,writeSlots,moveSlots,r1,hi.eq_iff] using dest)
  have hall := sequence_eval (clearProgram (slot 1)) _ _ _ _ _ _ h1
    (sequence_eval (prependProgram (writeSlots slot)) (addProgram (moveSlots slot)) _ _ _ _ _ h2 h3)
  have result : moveRegisters (moveSlots slot) (encodeWord word) acc r2=output slot word acc r := by
    funext j
    by_cases h0 : j=slot 0
    · subst j; simp [moveRegisters,moveSlots,r2,prepended,writeSlots,r1,output,hi.eq_iff]
    by_cases h1 : j=slot 1
    · subst j; simp [moveRegisters,moveSlots,r2,prepended,writeSlots,r1,output,hi.eq_iff]
    by_cases h2 : j=slot 2
    · subst j; simp [moveRegisters,moveSlots,output]
    · simp [moveRegisters,moveSlots,r2,prepended,writeSlots,r1,output,Function.update_of_ne,h0,h1,h2]
  have bound : WordBound S (output slot word acc r) := by
    exact ((small.update _ _ _ [] (by simp)).update _ _ _ [] (by simp)).update _ _ _ _ (by simpa using room)
  have hr : (program slot).Runs ((r (slot 1)).length+2+(3*word.length+3+(2*(encodeWord word).length+2)+1)+1) r
      (fun final => final=output slot word acc r ∧ WordBound S final) := by
    refine ⟨⟨.second (.second .halt),moveRegisters (moveSlots slot) (encodeWord word) acc r2⟩,?_,result,?_⟩
    simpa only [program,WordProgram.sequence,WordConfig.mapState,clearProgram] using hall
    · simpa only [result] using bound
  apply hr.mono
  have h := small (slot 1)
  have enc := encodeWord_length word
  omega

theorem output_frame (slot : Fin 3 → Fin (K+1)) (word acc : List Bool) (r : RegisterFile K)
    (j : Fin (K+1)) (h0 : j≠slot 0) (h1 : j≠slot 1) (h2 : j≠slot 2) : output slot word acc r j=r j := by
  simp only [output,Function.update_of_ne h0,Function.update_of_ne h1,Function.update_of_ne h2]

end QuartetApprox.MinCut.Word.PartitionEmit
