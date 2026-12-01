module
public import QuartetApprox.MinCutWordGrowRun
@[expose] public section
namespace QuartetApprox.MinCut

namespace Flow
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem residualSearch_step_right (vertices : List α) (c : Capacity α) (f : Assignment α)
    (fuel : Nat) (state : SearchState α) :
    grow vertices c f (residualSearch vertices c f fuel state)=
      residualSearch vertices c f (fuel+1) state := by
  induction fuel generalizing state with
  | zero => rfl
  | succ fuel ih =>
    cases next : nextEdge vertices c f state with
    | none => simp only [residualSearch,next,grow]
    | some e =>
      obtain ⟨x,y⟩ := e
      simpa only [residualSearch,next] using ih (advance state x y)

end Flow

namespace Word.Reach
open WordProgram

def slots : Fin 21 → Fin 24 := Fin.castLE (by decide)
theorem slots_injective : Function.Injective slots := by
  intro i j h
  exact Fin.ext (congrArg (fun k : Fin 24 => k.val) h)

def small (r : RegisterFile 23) : RegisterFile 20 := fun i => r (slots i)
def body := growProgram.mapRegisters slots
def writes : Finset (Fin 24) := growthWrites.image slots
def loopSlots : Fin 3 → Fin 24 := ![17,21,22]
theorem loopSlots_injective : Function.Injective loopSlots := by decide
def program := rangeProgram body loopSlots (23 : Fin 24)

def Code {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (s : Fin n) (state : Flow.SearchState (Fin n)) (r : RegisterFile 23) : Prop :=
  Flow.GoodSearch c f s state ∧ r 2=stateArray state ∧ r 14=[]

theorem Code.update {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (s : Fin n) (state : Flow.SearchState (Fin n)) (r : RegisterFile 23)
    (i : Fin 24) (word : List Bool) (h2 : i≠2) (h14 : i≠14)
    (code : Code c f s state r) : Code c f s state (Function.update r i word) := by
  simpa only [Code,Function.update_of_ne (Ne.symm h2),Function.update_of_ne (Ne.symm h14)] using code

theorem rangeState_eq {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (state : Flow.SearchState (Fin n)) (cursor : Nat) (hc : cursor≤n) :
    rangeState n (fun _ old => Flow.grow (List.finRange n) c f old) cursor state=
      Flow.residualSearch (List.finRange n) c f cursor state := by
  induction cursor with
  | zero => rfl
  | succ k ih =>
    have hk : k < n := by omega
    rw [rangeState_step n k _ state hk,ih (by omega)]
    exact Flow.residualSearch_step_right (List.finRange n) c f k state

end Word.Reach
end QuartetApprox.MinCut
