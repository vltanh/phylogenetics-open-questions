module
public import QuartetApprox.MinCutWordAdvanceRun
@[expose] public section
namespace QuartetApprox.MinCut.Word.PathAdvance
open WordProgram

def writes : Finset (Fin 21) := {2,3,4,6,7,8,9,10,13,14}

theorem output_frame {n : Nat} (state : Flow.SearchState (Fin n)) (x y : Fin n)
    (r : RegisterFile 20) (j : Fin 21) (outside : j∉writes) : output state x y r j=r j := by
  have hj : j≠2 ∧ j≠3 ∧ j≠4 ∧ j≠6 ∧ j≠7 ∧ j≠8 ∧ j≠9 ∧ j≠10 ∧ j≠13 ∧ j≠14 := by
    simpa [writes] using outside
  obtain ⟨h2,h3,h4,h6,h7,h8,h9,h10,h13,h14⟩ := hj
  unfold output
  rw [Function.update_of_ne h14]
  unfold replaced
  rw [writtenAt_frame replacePath _ _ _ _ j (by
    rintro ⟨i,hi⟩
    fin_cases i
    · exact h2 hi.symm
    · exact h4 hi.symm
    · exact h6 hi.symm
    · exact h7 hi.symm)]
  have hprefix : cleared state x y r j=fetched state x r j := by
    simp [cleared,prefixed,prepended,prependHead,copiedHead,copyRegisters,copyHead,h6,h7,h10,h13]
  rw [hprefix]
  unfold fetched
  rw [array_frame readX readX_injective _ _ _ j h7 h6 h8 h9]
  simp [copiedY,copiedX,copyRegisters,copyX,copyY,h3,h4,h13]

theorem fetched_bound {n : Nat} (state : Flow.SearchState (Fin n)) (x : Fin n)
    (r : RegisterFile 20) (S : Nat) (size : WordBound S r) (paths : r 2=stateArray state) :
    WordBound S (fetched state x r) := by
  have sz := copy_bound copyY (copiedX r) S (copy_bound copyX r S size)
  have pathCopy : copiedY r 2=stateArray state := by
    simpa [copiedY,copiedX,copyRegisters,copyX,copyY] using paths
  have hcode : encodeWords ((stateReadAt state x).before++stateWord state x::(stateReadAt state x).after)=
      stateArray state := by
    rw [← stateReadAt_value state x]
    exact stateReadAt_code state x
  exact arrayRegisters_size readX readX_injective (stateReadAt state x).before
    (stateReadAt state x).after (stateWord state x) (copiedY r) S sz
    (by simpa [readX] using pathCopy.trans hcode.symm)

theorem prefixed_bound {n : Nat} (state : Flow.SearchState (Fin n)) (x y : Fin n)
    (r : RegisterFile 20) (S : Nat) (size : WordBound S r) (paths : r 2=stateArray state)
    (newBound : (encodeWord (nodeWord y)++stateWord state x).length≤S) :
    WordBound S (prefixed state x y r) := by
  have old := copy_bound copyHead (fetched state x r) S (fetched_bound state x r S size paths)
  exact WordBound.update S _ (WordBound.update S _ old (prependHead 0) [] (by simp))
    (prependHead 1) _ newBound

private theorem written_bound (slot : Fin 4 → Fin 21) (hi : Function.Injective slot)
    (before after : List (List Bool)) (new : List Bool) (r : RegisterFile 20) (S : Nat)
    (size : WordBound S r) (arrayBound : (encodeWords (before++new::after)).length≤S) :
    WordBound S (writtenAt slot before after new r) := by
  intro j
  by_cases hj : ∃ i,slot i=j
  · obtain ⟨i,rfl⟩ := hj
    rw [writtenAt,hi.extend_apply]
    fin_cases i
    · exact arrayBound
    all_goals simp
  · rw [writtenAt_frame slot before after new r j hj]
    exact size j

theorem replaced_bound {n : Nat} (state : Flow.SearchState (Fin n)) (x y : Fin n)
    (r : RegisterFile 20) (S : Nat) (size : WordBound S r) (paths : r 2=stateArray state)
    (newBound : (encodeWord (nodeWord y)++stateWord state x).length≤S)
    (arrayBound : (stateArray (Flow.advance state x y)).length≤S) :
    WordBound S (replaced state x y r) := by
  have old := WordBound.update S _ (prefixed_bound state x y r S size paths newBound) 7 [] (by simp)
  exact written_bound replacePath replacePath_injective _ _ _ _ S old
    (by simpa only [← stateArray_advance state x y] using arrayBound)

theorem output_bound {n : Nat} (state : Flow.SearchState (Fin n)) (x y : Fin n)
    (r : RegisterFile 20) (S : Nat) (size : WordBound S r) (paths : r 2=stateArray state)
    (newBound : (encodeWord (nodeWord y)++stateWord state x).length≤S)
    (arrayBound : (stateArray (Flow.advance state x y)).length≤S) :
    WordBound S (output state x y r) :=
  WordBound.update S _ (replaced_bound state x y r S size paths newBound arrayBound) 14 [] (by simp)

theorem copyClock_bound (slot : Fin 3 → Fin 21) (r : RegisterFile 20) (S : Nat)
    (size : WordBound S r) : copyClock slot r≤10*(S+1) := by
  have h0 := size (slot 0)
  have h1 := size (slot 1)
  have h2 := size (slot 2)
  unfold copyClock
  omega

theorem clock_linear {n : Nat} (state : Flow.SearchState (Fin n)) (x y : Fin n)
    (r : RegisterFile 20) (S : Nat) (size : WordBound S r) (paths : r 2=stateArray state)
    (hy : r 16=nodeWord y) (newBound : (encodeWord (nodeWord y)++stateWord state x).length≤S)
    (arrayBound : (stateArray (Flow.advance state x y)).length≤S) : clock state x y r S≤120*(S+1) := by
  have h1 := copyClock_bound copyX r S size
  have h2 := copyClock_bound copyY (copiedX r) S (copy_bound copyX r S size)
  have h3 := copyClock_bound copyHead (fetched state x r) S (fetched_bound state x r S size paths)
  have h7 := prefixed_bound state x y r S size paths newBound 7
  have h14 := replaced_bound state x y r S size paths newBound arrayBound 14
  have pathLength : (stateArray state).length≤S := by simpa only [paths] using size 2
  have yLength : y.val≤S := by simpa only [hy,nodeWord,List.length_replicate] using size 16
  unfold clock
  omega

theorem runs_program {n : Nat} (state : Flow.SearchState (Fin n)) (x y : Fin n)
    (r : RegisterFile 20) (S : Nat) (size : WordBound S r)
    (paths : r 2=stateArray state) (hx : r 15=nodeWord x) (hy : r 16=nodeWord y)
    (newBound : (encodeWord (nodeWord y)++stateWord state x).length≤S)
    (arrayBound : (stateArray (Flow.advance state x y)).length≤S) :
    program.Runs (120*(S+1)) r (fun out => out=output state x y r) := by
  have he := eval_program state x y r S size paths hx hy
  have run : program.Runs (clock state x y r S) r (fun out => out=output state x y r) := ⟨_,he,rfl⟩
  exact run.mono (clock_linear state x y r S size paths hy newBound arrayBound)

end QuartetApprox.MinCut.Word.PathAdvance
