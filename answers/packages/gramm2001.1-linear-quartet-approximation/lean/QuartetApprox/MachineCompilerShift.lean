module
public import QuartetApprox.MachineCompilerReturn
@[expose] public section
namespace QuartetApprox.WordProgram
variable {K : Nat} {Q : Type}

def shiftContinuation (P : WordProgram K Q) (next : Q) : FiniteControl (TapeState K Q) :=
  P.tapeControl.withStart (.normal (.rewind (totalRegisters K) next))

def shiftMap (next : Q) : ShiftState (K+1) (TapeState K Q) → TapeState K Q
  | .shift r carry => .normal (.push r carry next)
  | .original q => q

/-- Every push-phase transition is the actual fixed-alphabet shift macro. -/
theorem shift_transition (P : WordProgram K Q) (next : Q)
    (q : ShiftState (K+1) (TapeState K Q)) (s : Symbol) :
    P.tapeControl.transition (shiftMap next q) s=
      ((shiftRegisters (K+1) (totalRegisters K) .blank (shiftContinuation P next)).transition q s).map
        (fun (q,w,d) => (shiftMap next q,w,d)) := by
  cases q with
  | shift r carry =>
    rcases r with ⟨n,hn⟩
    cases n with
    | zero => rfl
    | succ n =>
      cases s with
      | bit b => rfl
      | blank => cases n <;> rfl
  | original q =>
    change P.tapeControl.transition q s=
      ((P.tapeControl.transition q s).map (fun (q,w,d) => (ShiftState.original q,w,d))).map
        (fun (q,w,d) => (shiftMap next q,w,d))
    cases h : P.tapeControl.transition q s with
    | none => rfl
    | some step => rcases step with ⟨q,w,d⟩; rfl

theorem shift_run (P : WordProgram K Q) (next : Q) (r : Fin (K+2)) (carry : Symbol)
    (fuel : Nat) (left : List Symbol) (here : Symbol) (right : List Symbol) :
    P.tapeControl.run fuel ⟨.normal (.push r carry next),left,here,right⟩=
      (shiftRegisters (K+1) (totalRegisters K) .blank (shiftContinuation P next)).run fuel
        ⟨.shift r carry,left,here,right⟩ :=
  FiniteControl.run_map _ _ (shiftMap next) (shift_transition P next) fuel ⟨.shift r carry,left,here,right⟩

/-- The compiled program pushes the selected suffix one tape cell to the
right, then starts the counted return across the entire register file. -/
theorem shift_complete (P : WordProgram K Q) (next : Q)
    (words : List (List Bool)) (hne : words≠[]) (bound : words.length ≤ K+1)
    (carry : Symbol) (fuel : Nat) (left : List Symbol) :
    P.tapeControl.run ((registerTape words).length+fuel)
      ⟨.normal (.push ⟨words.length,by omega⟩ carry next),left,
        (registerTape words).headD .blank,(registerTape words).tail⟩=
    P.tapeControl.run fuel ⟨.normal (.rewind (totalRegisters K) next),
      (shiftWrites carry (registerTape words)).reverse++left,.blank,[]⟩ := by
  rw [shift_run,shiftRegisters.complete (K+1) (totalRegisters K) .blank (shiftContinuation P next)
    words hne bound carry fuel left]
  exact FiniteControl.run_withStart _ _ _ _

end QuartetApprox.WordProgram
