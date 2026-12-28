module
public import QuartetApprox.MachineCompilerReturn
@[expose] public section
namespace QuartetApprox.WordProgram
variable {K : Nat} {Q : Type}

def popMap (next : Q) : PopState (K+1) (TapeState K Q) → TapeState K Q
  | .read => .normal (.fixedRead (totalRegisters K) next)
  | .pull r => .normal (.pull r next)
  | .put r s => .normal (.put r s next)
  | .advance r => .normal (.advance r next)
  | .lastPut => .normal (.lastPut next)
  | .lastBack => .normal (.lastBack next)
  | .original q => q

def popContinuation (P : WordProgram K Q) (next : Q) : FiniteControl (TapeState K Q) :=
  P.tapeControl.withStart (.normal (.rewind (totalRegisters K) next))

/-- The deletion phases of the complete finite program preserve every actual
tape transition of the separately verified one-cell-hole macro. -/
theorem pop_transition (P : WordProgram K Q) (next : Q)
    (q : PopState (K+1) (TapeState K Q)) (s : Symbol) :
    P.tapeControl.transition (popMap next q) s=
      ((popRegisters (K+1) (totalRegisters K) (popContinuation P next)).transition q s).map
        (fun (q,w,d) => (popMap next q,w,d)) := by
  cases q with
  | read => cases s <;> rfl
  | pull r =>
    rcases r with ⟨n,hn⟩
    cases n with
    | zero => rfl
    | succ n =>
      cases s with
      | bit b => rfl
      | blank => cases n <;> rfl
  | put r written => rfl
  | advance r => rfl
  | lastPut => rfl
  | lastBack => rfl
  | original q =>
    change P.tapeControl.transition q s=
      ((P.tapeControl.transition q s).map (fun (q,w,d) => (PopState.original q,w,d))).map
        (fun (q,w,d) => (popMap next q,w,d))
    cases h : P.tapeControl.transition q s with
    | none => rfl
    | some step => rcases step with ⟨q,w,d⟩; rfl

theorem pop_run (P : WordProgram K Q) (next : Q) (r : Fin (K+2))
    (fuel : Nat) (left : List Symbol) (here : Symbol) (right : List Symbol) :
    P.tapeControl.run fuel ⟨.normal (.pull r next),left,here,right⟩=
      (popRegisters (K+1) (totalRegisters K) (popContinuation P next)).run fuel
        ⟨.pull r,left,here,right⟩ :=
  FiniteControl.run_map _ _ (popMap next) (pop_transition P next) fuel ⟨.pull r,left,here,right⟩

theorem pop_complete (P : WordProgram K Q) (next : Q)
    (words : List (List Bool)) (hne : words≠[]) (bound : words.length ≤ K+1)
    (fuel : Nat) (left : List Symbol) :
    P.tapeControl.run (3*(registerTape words).length+fuel)
      ⟨.normal (.pull ⟨words.length,by omega⟩ next),.blank::left,
        (registerTape words).headD .blank,(registerTape words).tail⟩=
    P.tapeControl.run fuel ⟨.normal (.rewind (totalRegisters K) next),
      (registerBody words).reverse++left,.blank,[.blank]⟩ := by
  rw [pop_run,popRegisters.pull_complete (K+1) (totalRegisters K) (popContinuation P next)
    words hne bound fuel left]
  exact FiniteControl.run_withStart _ _ _ _

end QuartetApprox.WordProgram
