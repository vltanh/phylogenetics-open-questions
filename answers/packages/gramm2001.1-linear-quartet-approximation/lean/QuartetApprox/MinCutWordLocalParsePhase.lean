module
public import QuartetApprox.MinCutWordLocalParseCount
@[expose] public section
namespace QuartetApprox.MinCut.Word.LocalParse
open WordProgram

def phaseCopy (source : Fin 8) : Fin 3 → Fin 8 := ![source,5,7]
def phaseCore (counter : Fin 8) : Fin 2 → Fin 8 := ![5,counter]
def phase {Q : Type} (P : WordProgram 1 Q) (source counter : Fin 8) :=
  sequence (copyProgram (phaseCopy source)) (sequence (clearProgram counter) (P.mapRegisters (phaseCore counter)))

/-- Copy the saved source, clear its result counter, and execute the
checked concrete counter program. No source word is consumed in place. -/
theorem phase_runs {Q : Type} (P : WordProgram 1 Q) (terminal : Q) (source counter : Fin 8)
    (copyInjective : Function.Injective (phaseCopy source)) (coreInjective : Function.Injective (phaseCore counter))
    (counter5 : counter≠5) (counter7 : counter≠7) (input out : List Bool) (fuel S B : Nat)
    (exec : P.eval fuel ⟨P.start,![input,[]]⟩=some ⟨terminal,![[],out]⟩)
    (clock : fuel≤3*(S+1)) (size : out.length≤B) (enough : S≤B)
    (r : RegisterFile 7) (small : WordBound S r) (saved : r source=input) :
    (phase P source counter).Runs (20*(S+1)) r (fun final =>
      (∀ j,j≠counter → j≠5 → j≠7 → final j=r j) ∧ final counter=out ∧ WordBound B final) := by
  let copied := copyRegisters (phaseCopy source) r
  let cleared := Function.update copied counter []
  have hcopy := copyProgram_eval (phaseCopy source) copyInjective r
  have hclear := eval_clearProgram counter copied
  have b1 := AugmentMatrix.copy_bound (phaseCopy source) r S small
  have b2 : WordBound S cleared := WordBound.update S copied b1 counter [] (by simp)
  have bB : WordBound B cleared := fun j => (b2 j).trans enough
  have sourceWord : cleared (phaseCore counter 0)=input := by
    simp only [phaseCore,Matrix.cons_val,cleared,Function.update_of_ne counter5.symm]
    exact (copyRegisters_target (phaseCopy source) r).trans saved
  have empty : cleared (phaseCore counter 1)=[] := Function.update_self _ _ _
  obtain ⟨last,hlast,hp⟩ := counter_saved P terminal (phaseCore counter) coreInjective input out fuel B exec
    cleared sourceWord empty bB size
  have hlast := sequence_eval (clearProgram counter) (P.mapRegisters (phaseCore counter)) _ _ _ _ _ hclear hlast
  have hall := sequence_eval (copyProgram (phaseCopy source)) _ _ _ _ _ _ hcopy hlast
  have hr : (phase P source counter).Runs
      ((r 5).length+(r 7).length+7*(r source).length+10+((copied counter).length+2+fuel+1)+1) r
      (fun final => (∀ j,j≠counter → j≠5 → j≠7 → final j=r j) ∧ final counter=out ∧ WordBound B final) := by
    refine ⟨last.mapState (fun q => SequenceState.second (SequenceState.second q)),?_,?_,hp.2.1,hp.2.2.2⟩
    · simpa only [phase,phaseCopy,Matrix.cons_val,WordProgram.sequence,WordConfig.mapState] using hall
    · intro j hc h5 h7
      have he := hp.2.2.1 j h5 hc
      exact he.trans ((Function.update_of_ne hc _ _).trans (copyRegisters_frame (phaseCopy source) r j h5 h7))
  apply hr.mono
  have h5 := small 5
  have h7 := small 7
  have hs := small source
  have hc : (copied counter).length≤S := b1 counter
  omega

end QuartetApprox.MinCut.Word.LocalParse
