module
public import QuartetApprox.MachineTape
@[expose] public section
namespace QuartetApprox

/-- Stationary writes are convenient syntax, compiled below into the original
left/right-only, three-symbol tape model. -/
structure StayControl (Q : Type) where
  start : Q
  transition : Q → Symbol → Option (Q × Symbol × Option Bool)

namespace StayControl
variable {Q : Type}

def run (P : StayControl Q) : Nat → FiniteControl.Cfg Q → Option (List Bool)
  | 0,_ => none
  | fuel+1,c =>
    match P.transition c.state c.here with
    | none => some (bits (c.here::c.right))
    | some (next,written,some true) =>
      run P fuel ⟨next,written::c.left,c.right.headD .blank,c.right.tail⟩
    | some (next,written,some false) =>
      run P fuel ⟨next,c.left.tail,c.left.headD .blank,written::c.right⟩
    | some (next,written,none) => run P fuel ⟨next,c.left,written,c.right⟩

inductive State (Q : Type) where
  | normal (q : Q)
  | bounce (q : Q)
  deriving DecidableEq,Fintype

/-- A stationary write becomes a right move followed by a restoring left
move. The auxiliary state remembers only the finite next control state. -/
def lower (P : StayControl Q) : FiniteControl (State Q) where
  start := .normal P.start
  transition q s := match q with
    | .normal q => (P.transition q s).map fun (next,written,dir) =>
        match dir with
        | none => (.bounce next,written,true)
        | some d => (.normal next,written,d)
    | .bounce q => some (.normal q,s,false)

/-- A stationary action has exactly two original-model moves, with any
implicit blank padding normalized by the proved tape equivalence. -/
theorem lower_stay (P : StayControl Q) (q next : Q) (left : List Symbol)
    (here written : Symbol) (right : List Symbol) (fuel : Nat)
    (h : P.transition q here=some (next,written,none)) :
    P.lower.run (fuel+2) ⟨.normal q,left,here,right⟩=
      P.lower.run fuel ⟨.normal next,left,written,right⟩ := by
  have ht : P.lower.transition (.normal q) here=some (.bounce next,written,true) := by
    simp only [lower,h,Option.map_some]
  have hb : P.lower.transition (.bounce next) (right.headD .blank)=
      some (.normal next,right.headD .blank,false) := rfl
  rw [show fuel+2=(fuel+1)+1 by omega,
    FiniteControl.move_right P.lower (fuel+1) _ _ _ _ _ _ ht,
    FiniteControl.move_left P.lower fuel _ _ _ _ _ _ hb]
  cases right with
  | cons b bs => rfl
  | nil =>
    simpa only [List.headD_nil,List.tail_nil,List.tail_cons,List.headD_cons,
      List.nil_append,List.replicate_succ,List.replicate_zero] using
      FiniteControl.right_blank_padding P.lower fuel (.normal next) left written [] 1

/-- Halting in the stationary syntax halts in the original move model. -/
theorem lower_halt (P : StayControl Q) (q : Q) (left : List Symbol)
    (here : Symbol) (right : List Symbol) (fuel : Nat) (h : P.transition q here=none) :
    P.lower.run (fuel+1) ⟨.normal q,left,here,right⟩=some (bits (here::right)) := by
  simp only [FiniteControl.run,lower,h,Option.map_none]

/-- Every halting stationary-control run has an original-alphabet execution
using at most twice its fuel. No general computation theorem is assumed. -/
theorem simulate (P : StayControl Q) (fuel : Nat) (c : FiniteControl.Cfg Q)
    (out : List Bool) (h : P.run fuel c=some out) :
    P.lower.run (2*fuel) ⟨.normal c.state,c.left,c.here,c.right⟩=some out := by
  induction fuel generalizing c with
  | zero => simp [run] at h
  | succ fuel ih =>
    have htime : 2*(fuel+1)=(2*fuel+1)+1 := by omega
    rw [htime]
    cases ht : P.transition c.state c.here with
    | none => simpa only [run,ht,FiniteControl.run,lower,Option.map_none] using h
    | some step =>
      rcases step with ⟨next,written,dir⟩
      cases dir with
      | some d =>
        cases d with
        | false =>
          have hh : P.run fuel ⟨next,c.left.tail,c.left.headD .blank,written::c.right⟩=some out := by
            simpa only [run,ht] using h
          have hl := FiniteControl.run_add_fuel P.lower (2*fuel) 1 _ out
            (ih _ hh)
          simpa only [FiniteControl.run,lower,ht,Option.map_some] using hl
        | true =>
          have hh : P.run fuel ⟨next,written::c.left,c.right.headD .blank,c.right.tail⟩=some out := by
            simpa only [run,ht] using h
          have hl := FiniteControl.run_add_fuel P.lower (2*fuel) 1 _ out
            (ih _ hh)
          simpa only [FiniteControl.run,lower,ht,Option.map_some] using hl
      | none =>
        have hh : P.run fuel ⟨next,c.left,written,c.right⟩=some out := by
          simpa only [run,ht] using h
        have hl := ih _ hh
        have hstep : P.lower.transition (.normal c.state) c.here=
            some (.bounce next,written,true) := by simp only [lower,ht,Option.map_some]
        rw [FiniteControl.move_right P.lower (2*fuel+1) _ _ _ _ _ _ hstep]
        have hback : P.lower.transition (.bounce next) (c.right.headD .blank)=
            some (.normal next,c.right.headD .blank,false) := rfl
        rw [FiniteControl.move_left P.lower (2*fuel) _ _ _ _ _ _ hback]
        cases hr : c.right with
        | cons b bs => simpa only [hr,List.headD_cons,List.tail_cons,List.tail_cons] using hl
        | nil =>
          simp only [hr] at hl
          have hp := FiniteControl.right_blank_padding P.lower (2*fuel)
            (.normal next) c.left written [] 1
          simp only [List.nil_append,List.replicate_succ,List.replicate_zero] at hp
          simpa only [hr,List.headD_nil,List.tail_nil,List.tail_cons,List.headD_cons] using hp.trans hl

/-- Compiling the finite state renaming gives an actual original machine. -/
noncomputable def compile [Fintype Q] (P : StayControl Q) : Machine := P.lower.compile

theorem executes [Fintype Q] (P : StayControl Q) (input output : List Bool) (fuel : Nat)
    (h : P.run fuel ⟨P.start,[],(input.map Symbol.bit).headD .blank,
      (input.map Symbol.bit).tail⟩=some output) :
    QuartetApprox.executes P.compile input output (2*fuel) := by
  apply FiniteControl.executes_of_run
  exact P.simulate fuel _ output h

end StayControl
end QuartetApprox
