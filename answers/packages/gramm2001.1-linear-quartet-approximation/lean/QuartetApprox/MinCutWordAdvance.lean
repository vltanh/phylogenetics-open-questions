module
public import QuartetApprox.MinCutWordSweep
public import QuartetApprox.MinCutWordWrite
@[expose] public section
namespace QuartetApprox.MinCut.Word.PathAdvance
open WordProgram

def copyX : Fin 3 → Fin 21 := ![15,3,13]
def copyY : Fin 3 → Fin 21 := ![16,4,13]
def readX : Fin 6 → Fin 21 := ![2,3,7,6,8,9]
def copyHead : Fin 3 → Fin 21 := ![16,10,13]
def prependHead : Fin 2 → Fin 21 := ![10,6]
def replacePath : Fin 4 → Fin 21 := ![2,4,6,7]

theorem copyX_injective : Function.Injective copyX := by decide
theorem copyY_injective : Function.Injective copyY := by decide
theorem readX_injective : Function.Injective readX := by decide
theorem copyHead_injective : Function.Injective copyHead := by decide
theorem prependHead_injective : Function.Injective prependHead := by decide
theorem replacePath_injective : Function.Injective replacePath := by decide

/-- After a successful pair search, read its source path, prepend the target,
replace exactly that target entry, and reset the found flag for the next scan. -/
def program := sequence (copyProgram copyX)
  (sequence (copyProgram copyY)
    (sequence (arrayProgram readX)
      (sequence (copyProgram copyHead)
        (sequence (prependProgram prependHead)
          (sequence (clearProgram (7 : Fin 21))
            (sequence (writeAtProgram replacePath) (clearProgram (14 : Fin 21))))))))

def copiedX (r : RegisterFile 20) := copyRegisters copyX r
def copiedY (r : RegisterFile 20) := copyRegisters copyY (copiedX r)
noncomputable def fetched {n : Nat} (state : Flow.SearchState (Fin n))
    (x : Fin n) (r : RegisterFile 20) :=
  arrayRegisters readX (stateReadAt state x).after (stateWord state x) (copiedY r)
noncomputable def copiedHead {n : Nat} (state : Flow.SearchState (Fin n))
    (x : Fin n) (r : RegisterFile 20) := copyRegisters copyHead (fetched state x r)
noncomputable def prefixed {n : Nat} (state : Flow.SearchState (Fin n))
    (x y : Fin n) (r : RegisterFile 20) :=
  prepended prependHead (nodeWord y) (stateWord state x) (copiedHead state x r)
noncomputable def cleared {n : Nat} (state : Flow.SearchState (Fin n))
    (x y : Fin n) (r : RegisterFile 20) := Function.update (prefixed state x y r) 7 []
noncomputable def replaced {n : Nat} (state : Flow.SearchState (Fin n))
    (x y : Fin n) (r : RegisterFile 20) :=
  writtenAt replacePath (stateReadAt state y).before (stateReadAt state y).after
    (encodeWord (nodeWord y)++stateWord state x) (cleared state x y r)
noncomputable def output {n : Nat} (state : Flow.SearchState (Fin n))
    (x y : Fin n) (r : RegisterFile 20) := Function.update (replaced state x y r) 14 []

theorem output_paths {n : Nat} (state : Flow.SearchState (Fin n))
    (x y : Fin n) (r : RegisterFile 20) : output state x y r 2=stateArray (Flow.advance state x y) := by
  unfold output
  rw [Function.update_of_ne (by decide : (2 : Fin 21)≠14)]
  have h := writtenAt_value replacePath replacePath_injective
    (stateReadAt state y).before (stateReadAt state y).after
    (encodeWord (nodeWord y)++stateWord state x) (cleared state x y r)
  exact h.trans (stateArray_advance state x y).symm

theorem output_flag {n : Nat} (state : Flow.SearchState (Fin n))
    (x y : Fin n) (r : RegisterFile 20) : output state x y r 14=[] := Function.update_self _ _ _

def copyClock (slot : Fin 3 → Fin 21) (r : RegisterFile 20) : Nat :=
  (r (slot 1)).length+(r (slot 2)).length+7*(r (slot 0)).length+10

noncomputable def clock {n : Nat} (state : Flow.SearchState (Fin n))
    (x y : Fin n) (r : RegisterFile 20) (S : Nat) : Nat :=
  copyClock copyX r+copyClock copyY (copiedX r)+33*(S+1)+
    copyClock copyHead (fetched state x r)+(3*y.val+3)+
      ((prefixed state x y r) 7).length+2+
        10*((stateArray state).length+(encodeWord (nodeWord y)++stateWord state x).length+1)+
          ((replaced state x y r) 14).length+2+7

theorem copy_bound (slot : Fin 3 → Fin 21) (r : RegisterFile 20) (S : Nat)
    (size : WordBound S r) : WordBound S (copyRegisters slot r) := by
  intro i
  by_cases h1 : i=slot 1
  · subst i
    simpa only [copyRegisters,Function.update_self] using size (slot 0)
  · by_cases h2 : i=slot 2
    · subst i
      simp only [copyRegisters,Function.update_of_ne h1,Function.update_self,List.length_nil]
      exact Nat.zero_le S
    · simpa only [copyRegisters,Function.update_of_ne h1,Function.update_of_ne h2] using size i

end QuartetApprox.MinCut.Word.PathAdvance
