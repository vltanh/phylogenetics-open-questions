module
public import QuartetApprox.MachineProgram
public import QuartetApprox.MachinePop
public import QuartetApprox.MachineStay
@[expose] public section
namespace QuartetApprox

namespace FiniteControl
/-- Enter an existing control graph at a named state. -/
def withStart {Q : Type} (P : FiniteControl Q) (q : Q) : FiniteControl Q := ⟨q,P.transition⟩

theorem run_withStart {Q : Type} (P : FiniteControl Q) (q : Q) (fuel : Nat) (c : Cfg Q) :
    (P.withStart q).run fuel c=P.run fuel c := by
  have ht : ∀ r s,P.transition (id r) s=
      ((P.withStart q).transition r s).map (fun (r,w,d) => (id r,w,d)) := by
    intro r s
    change P.transition r s=(P.transition r s).map (fun (r,w,d) => (r,w,d))
    cases h : P.transition r s with
    | none => rfl
    | some step => rcases step with ⟨r,w,d⟩; rfl
  exact ((P.withStart q).run_map P id ht fuel c).symm
end FiniteControl

/-- All counters in the compiled control count registers, not stored bits.
They are bounded by the fixed register count of the finite program. -/
inductive WordMachineState (K : Nat) (Q : Type) where
  | main (q : Q)
  | seekPush (remaining : Fin (K+2)) (index : Fin (K+1)) (bit : Bool) (next : Q)
  | push (remaining : Fin (K+2)) (carry : Symbol) (next : Q)
  | seekPop (remaining : Fin (K+2)) (index : Fin (K+1)) (empty zero one : Q)
  | pop (index : Fin (K+1)) (empty zero one : Q)
  | fixedRead (remaining : Fin (K+2)) (next : Q)
  | pull (remaining : Fin (K+2)) (next : Q)
  | put (remaining : Fin (K+2)) (written : Symbol) (next : Q)
  | advance (remaining : Fin (K+2)) (next : Q)
  | lastPut (next : Q)
  | lastBack (next : Q)
  | rewind (remaining : Fin (K+2)) (next : Q)
  deriving DecidableEq,Fintype

namespace WordProgram
variable {K : Nat} {Q : Type}

def totalRegisters (K : Nat) : Fin (K+2) := ⟨K+1,by omega⟩

def beforeRegisters (index : Fin (K+1)) : Fin (K+2) := ⟨index.val,by omega⟩

def suffixRegisters (index : Fin (K+1)) : Fin (K+2) := ⟨K+1-index.val,by omega⟩

/-- Original left/right transitions for the push phase. -/
def pushStep (remaining : Fin (K+2)) (carry : Symbol) (next : Q) (s : Symbol) :
    Option (WordMachineState K Q × Symbol × Bool) :=
  if remaining.val=0 then none else match s with
  | .bit b => some (.push remaining (.bit b) next,carry,true)
  | .blank => if remaining.val=1 then some (.rewind (totalRegisters K) next,carry,true)
    else some (.push ⟨remaining.val-1,by omega⟩ .blank next,carry,true)

/-- The observed leading bit selects the branch before any deletion. Empty
registers return across the prefix without shifting the trailing registers. -/
def popStep (index : Fin (K+1)) (empty zero one : Q) (s : Symbol) :
    Option (WordMachineState K Q × Symbol × Bool) := match s with
  | .blank => some (.rewind (beforeRegisters index) empty,.blank,false)
  | .bit b => some (.pull (suffixRegisters index) (if b then one else zero),.blank,true)

/-- Every auxiliary operation is an actual original-alphabet tape move. -/
def movingStep : WordMachineState K Q → Symbol →
    Option (WordMachineState K Q × Symbol × Bool)
  | .main _,_ => none
  | .seekPush remaining index b next,s =>
    if h : remaining.val=0 then pushStep (suffixRegisters index) (.bit b) next s
    else match s with
      | .bit a => some (.seekPush remaining index b next,.bit a,true)
      | .blank => some (.seekPush ⟨remaining.val-1,by omega⟩ index b next,.blank,true)
  | .push remaining carry next,s => pushStep remaining carry next s
  | .seekPop remaining index empty zero one,s =>
    if h : remaining.val=0 then popStep index empty zero one s
    else match s with
      | .bit a => some (.seekPop remaining index empty zero one,.bit a,true)
      | .blank => some (.seekPop ⟨remaining.val-1,by omega⟩ index empty zero one,.blank,true)
  | .pop index empty zero one,s => popStep index empty zero one s
  | .fixedRead remaining next,s => match s with
    | .blank => none
    | .bit _ => some (.pull remaining next,.blank,true)
  | .pull remaining next,s =>
    if remaining.val=0 then none else match s with
      | .bit b => some (.put remaining (.bit b) next,.bit b,false)
      | .blank => if remaining.val=1 then some (.lastPut next,.blank,false)
        else some (.put ⟨remaining.val-1,by omega⟩ .blank next,.blank,false)
  | .put remaining written next,_ => some (.advance remaining next,written,true)
  | .advance remaining next,_ => some (.pull remaining next,.blank,true)
  | .lastPut next,_ => some (.lastBack next,.blank,true)
  | .lastBack next,_ => some (.rewind (totalRegisters K) next,.blank,false)
  | .rewind remaining next,s => match s with
    | .bit b => some (.rewind remaining next,.bit b,false)
    | .blank => if h : remaining.val=0 then some (.main next,.blank,true)
      else some (.rewind ⟨remaining.val-1,by omega⟩ next,.blank,false)

/-- Explicit finite instruction dispatch plus the verified scanning/shifting
phases. Stationary dispatch is lowered by StayControl into two real moves. -/
def control (P : WordProgram K Q) : StayControl (WordMachineState K Q) where
  start := .main P.start
  transition q s := match q with
    | .main q => match P.code q with
      | .halt => none
      | .push index b next => some (.seekPush (beforeRegisters index) index b next,s,none)
      | .pop index empty zero one => some (.seekPop (beforeRegisters index) index empty zero one,s,none)
    | q => (movingStep q s).map (fun (q,w,d) => (q,w,some d))

/-- The compiler's actual finite control in the original left/right model. -/
def tapeControl (P : WordProgram K Q) : FiniteControl (StayControl.State (WordMachineState K Q)) :=
  P.control.lower

/-- The concrete original-model machine. This definition supplies no
correctness or runtime premise; both require the tape-level phase proofs. -/
noncomputable def machine [Fintype Q] (P : WordProgram K Q) : Machine := P.tapeControl.compile

end WordProgram
end QuartetApprox
