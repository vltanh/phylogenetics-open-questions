module
public import QuartetApprox.MachineCompiler
@[expose] public section
namespace QuartetApprox.WordProgram
variable {K : Nat} {Q : Type}

abbrev TapeState (K : Nat) (Q : Type) := StayControl.State (WordMachineState K Q)

def returnContinuation (P : WordProgram K Q) (next : Q) : FiniteControl (TapeState K Q) :=
  P.tapeControl.withStart (.normal (.main next))

def returnMap (next : Q) : ReturnState (K+1) (TapeState K Q) → TapeState K Q
  | .scan r => .normal (.rewind r next)
  | .original q => q

/-- The compiled return phase has exactly the transitions of the independently
verified tape macro, including its continuation states. -/
theorem return_transition (P : WordProgram K Q) (next : Q)
    (q : ReturnState (K+1) (TapeState K Q)) (s : Symbol) :
    P.tapeControl.transition (returnMap next q) s=
      ((returnRegisters (K+1) (totalRegisters K) (returnContinuation P next)).transition q s).map
        (fun (q,w,d) => (returnMap next q,w,d)) := by
  cases q with
  | scan r =>
    cases s with
    | bit b => rfl
    | blank =>
      rcases r with ⟨n,hn⟩
      cases n <;> rfl
  | original q =>
    change P.tapeControl.transition q s=
      ((P.tapeControl.transition q s).map (fun (q,w,d) => (ReturnState.original q,w,d))).map
        (fun (q,w,d) => (returnMap next q,w,d))
    cases h : P.tapeControl.transition q s with
    | none => rfl
    | some step => rcases step with ⟨q,w,d⟩; rfl

theorem return_run (P : WordProgram K Q) (next : Q) (r : Fin (K+2)) (fuel : Nat)
    (left : List Symbol) (here : Symbol) (right : List Symbol) :
    P.tapeControl.run fuel ⟨.normal (.rewind r next),left,here,right⟩=
      (returnRegisters (K+1) (totalRegisters K) (returnContinuation P next)).run fuel
        ⟨.scan r,left,here,right⟩ :=
  FiniteControl.run_map _ _ (returnMap next) (return_transition P next) fuel ⟨.scan r,left,here,right⟩

/-- Exact return cost in the complete finite program, with no oracle for
register operations and no change to the underlying tape model. -/
theorem return_complete (P : WordProgram K Q) (next : Q)
    (words : List (List Bool)) (bound : words.length ≤ K+1)
    (fuel : Nat) (left right : List Symbol) :
    P.tapeControl.run ((registerTape words).length+1+fuel)
      ⟨.normal (.rewind ⟨words.length,by omega⟩ next),
        ((registerTape words).reverse++Symbol.blank::left).tail,
        ((registerTape words).reverse++Symbol.blank::left).headD .blank,right⟩=
    P.tapeControl.run fuel ⟨.normal (.main next),.blank::left,
      (registerTape words++right).headD .blank,(registerTape words++right).tail⟩ := by
  rw [return_run]
  rw [returnRegisters.complete (K+1) (totalRegisters K) (returnContinuation P next)
    words bound fuel left right]
  exact FiniteControl.run_withStart _ _ _ _

end QuartetApprox.WordProgram
