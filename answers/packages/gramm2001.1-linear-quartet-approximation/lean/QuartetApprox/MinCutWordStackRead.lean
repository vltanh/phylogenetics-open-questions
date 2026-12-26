module
public import QuartetApprox.MinCutWordAugmentRead
public import QuartetApprox.MinCutWordAdd
@[expose] public section
namespace QuartetApprox.MinCut.Word.StackRead
open WordProgram
variable {K : Nat}

def readSlots (slot : Fin 3 → Fin (K+1)) : Fin 2 → Fin (K+1) := fun i => slot (![0,2] i)
def moveSlots (slot : Fin 3 → Fin (K+1)) : Fin 2 → Fin (K+1) := fun i => slot (![2,1] i)
theorem readSlots_injective (slot : Fin 3 → Fin (K+1)) (hi : Function.Injective slot) : Function.Injective (readSlots slot) := by
  apply hi.comp
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all
 theorem moveSlots_injective (slot : Fin 3 → Fin (K+1)) (hi : Function.Injective slot) : Function.Injective (moveSlots slot) := by
  apply hi.comp
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

def program (slot : Fin 3 → Fin (K+1)) := sequence (AugmentRead.program (readSlots slot))
  (sequence (clearProgram (slot 1)) (addProgram (moveSlots slot)))

theorem runs_program (slot : Fin 3 → Fin (K+1)) (hi : Function.Injective slot)
    (word rest : List Bool) (r : RegisterFile K) (S : Nat) (size : WordBound S r)
    (source : r (slot 0)=encodeWord word++rest) :
    (program slot).Runs (15*(S+1)) r (fun out => out (slot 0)=rest ∧ out (slot 1)=word ∧ out (slot 2)=[] ∧
      WordBound S out ∧ ∀ j,(¬∃ i,slot i=j) → out j=r j) := by
  obtain ⟨first,he1,hrest,hword,frame,firstBound⟩ := AugmentRead.read_runs (readSlots slot)
    (readSlots_injective slot hi) word rest r S size source
  let cleared := Function.update first.registers (slot 1) []
  have he2 := eval_clearProgram (slot 1) first.registers
  have clearedBound := firstBound.update S first.registers (slot 1) [] (by simp)
  have sourceWord : cleared (moveSlots slot 0)=word.reverse := by
    simpa only [cleared,moveSlots,readSlots,Matrix.cons_val,Function.update_of_ne (hi.ne (show (2 : Fin 3)≠1 by decide))] using hword
  have destEmpty : cleared (moveSlots slot 1)=[] := by simp [cleared,moveSlots]
  have he3 := eval_move (moveSlots slot) (moveSlots_injective slot hi) word.reverse [] cleared sourceWord destEmpty
  let out := moveRegisters (moveSlots slot) word.reverse [] cleared
  have h23 := sequence_eval (clearProgram (slot 1)) (addProgram (moveSlots slot)) _ _ _ _ _ he2 he3
  have whole := sequence_eval (AugmentRead.program (readSlots slot))
    (sequence (clearProgram (slot 1)) (addProgram (moveSlots slot))) _ _ _ _ _ he1 h23
  have inputLength := size (slot 0)
  rw [source,List.length_append,encodeWord_length] at inputLength
  have outBound : WordBound S out := by
    dsimp only [out,moveRegisters]
    exact (clearedBound.update S cleared (moveSlots slot 0) [] (by simp)).update S _ (moveSlots slot 1) _
      (by simp only [List.length_append,List.length_reverse,List.length_nil]; omega)
  have run : (program slot).Runs (5*(S+1)+((first.registers (slot 1)).length+2+(2*word.reverse.length+2)+1)+1) r
      (fun out => out (slot 0)=rest ∧ out (slot 1)=word ∧ out (slot 2)=[] ∧ WordBound S out ∧
        ∀ j,(¬∃ i,slot i=j) → out j=r j) := by
    refine ⟨⟨.second (.second .halt),out⟩,?_,?_,?_,?_,outBound,?_⟩
    · simpa only [program,WordProgram.sequence,WordConfig.mapState,out] using whole
    · simpa only [out,moveRegisters,moveSlots,cleared,Matrix.cons_val,
        Function.update_of_ne (hi.ne (show (0 : Fin 3)≠1 by decide)),
        Function.update_of_ne (hi.ne (show (0 : Fin 3)≠2 by decide)),
        show readSlots slot 0=slot 0 from rfl] using hrest
    · simp [out,moveRegisters,moveSlots]
    · simp [out,moveRegisters,moveSlots,hi.eq_iff]
    · intro j hj
      have ne (i : Fin 3) : j≠slot i := by intro h; exact hj ⟨i,h.symm⟩
      simpa only [out,moveRegisters,moveSlots,cleared,Matrix.cons_val,
        Function.update_of_ne (ne 1),Function.update_of_ne (ne 2)] using
        frame j (by simpa only [readSlots,Matrix.cons_val] using ne 0)
          (by simpa only [readSlots,Matrix.cons_val] using ne 2)
  apply run.mono
  have work := firstBound (slot 1)
  simp only [List.length_reverse]
  omega

end QuartetApprox.MinCut.Word.StackRead
