module
public import QuartetApprox.MinCutWordWrite
public import QuartetApprox.MinCutWordStackRead
@[expose] public section
namespace QuartetApprox.MinCut.Word.StackPush
open WordProgram
variable {K : Nat}

def moveSlots (slot : Fin 3 → Fin (K+1)) : Fin 2 → Fin (K+1) := fun i => slot (![0,2] i)
def writeSlots (slot : Fin 3 → Fin (K+1)) : Fin 2 → Fin (K+1) := fun i => slot (![2,1] i)
theorem moveSlots_injective (slot : Fin 3 → Fin (K+1)) (hi : Function.Injective slot) : Function.Injective (moveSlots slot) := by
  apply hi.comp
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all
 theorem writeSlots_injective (slot : Fin 3 → Fin (K+1)) (hi : Function.Injective slot) : Function.Injective (writeSlots slot) := by
  apply hi.comp
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

def program (slot : Fin 3 → Fin (K+1)) := sequence (clearProgram (slot 2))
  (sequence (addProgram (moveSlots slot)) (prependProgram (writeSlots slot)))

theorem runs_program (slot : Fin 3 → Fin (K+1)) (hi : Function.Injective slot)
    (word rest : List Bool) (r : RegisterFile K) (S : Nat) (size : WordBound S r)
    (source : r (slot 0)=word) (agenda : r (slot 1)=rest) (space : (encodeWord word++rest).length≤S) :
    (program slot).Runs (15*(S+1)) r (fun out => out (slot 0)=[] ∧ out (slot 1)=encodeWord word++rest ∧
      out (slot 2)=[] ∧ WordBound S out ∧ ∀ j,(¬∃ i,slot i=j) → out j=r j) := by
  let cleared := Function.update r (slot 2) []
  have he1 := eval_clearProgram (slot 2) r
  have clearBound := size.update S r (slot 2) [] (by simp)
  have sourceWord : cleared (moveSlots slot 0)=word := by
    simpa only [cleared,moveSlots,Matrix.cons_val,Function.update_of_ne (hi.ne (show (0 : Fin 3)≠2 by decide))] using source
  have empty : cleared (moveSlots slot 1)=[] := by simp [cleared,moveSlots]
  let moved := moveRegisters (moveSlots slot) word [] cleared
  have he2 := eval_move (moveSlots slot) (moveSlots_injective slot hi) word [] cleared sourceWord empty
  have reverseWord : moved (writeSlots slot 0)=word.reverse := by simp [moved,moveRegisters,moveSlots,writeSlots]
  have savedAgenda : moved (writeSlots slot 1)=rest := by
    simpa only [moved,moveRegisters,moveSlots,writeSlots,cleared,Matrix.cons_val,
      Function.update_of_ne (hi.ne (show (1 : Fin 3)≠2 by decide)),
      Function.update_of_ne (hi.ne (show (1 : Fin 3)≠0 by decide))] using agenda
  have he3 := eval_prepend (writeSlots slot) (writeSlots_injective slot hi) word rest moved reverseWord savedAgenda
  let out := prepended (writeSlots slot) word rest moved
  have h23 := sequence_eval (addProgram (moveSlots slot)) (prependProgram (writeSlots slot)) _ _ _ _ _ he2 he3
  have whole := sequence_eval (clearProgram (slot 2))
    (sequence (addProgram (moveSlots slot)) (prependProgram (writeSlots slot))) _ _ _ _ _ he1 h23
  have wordSize : word.length≤S := by simpa only [source] using size (slot 0)
  have movedBound : WordBound S moved := by
    dsimp only [moved,moveRegisters]
    exact (clearBound.update S cleared (moveSlots slot 0) [] (by simp)).update S _ (moveSlots slot 1) _
      (by simpa only [List.length_append,List.length_reverse,List.length_nil,Nat.add_zero] using wordSize)
  have outBound : WordBound S out := by
    dsimp only [out,prepended]
    exact (movedBound.update S moved (writeSlots slot 0) [] (by simp)).update S _ (writeSlots slot 1) _ space
  have run : (program slot).Runs ((r (slot 2)).length+2+(2*word.length+2+(3*word.length+3)+1)+1) r
      (fun out => out (slot 0)=[] ∧ out (slot 1)=encodeWord word++rest ∧ out (slot 2)=[] ∧
        WordBound S out ∧ ∀ j,(¬∃ i,slot i=j) → out j=r j) := by
    refine ⟨⟨.second (.second .halt),out⟩,?_,?_,?_,?_,outBound,?_⟩
    · simpa only [program,clearProgram,WordProgram.sequence,WordConfig.mapState,out] using whole
    · simp [out,prepended,writeSlots,moved,moveRegisters,moveSlots,Function.update,hi.eq_iff]
    · simp [out,prepended,writeSlots]
    · simp [out,prepended,writeSlots,hi.eq_iff]
    · intro j hj
      have ne (i : Fin 3) : j≠slot i := by intro h; exact hj ⟨i,h.symm⟩
      simp only [out,prepended,writeSlots,moved,moveRegisters,moveSlots,cleared,Matrix.cons_val,
        Function.update_of_ne (ne 0),Function.update_of_ne (ne 1),Function.update_of_ne (ne 2)]
  have temp := size (slot 2)
  exact run.mono (by omega)

end QuartetApprox.MinCut.Word.StackPush
