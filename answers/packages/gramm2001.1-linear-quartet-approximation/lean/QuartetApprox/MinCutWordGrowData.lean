module
public import QuartetApprox.MinCutWordAdvanceBounds
@[expose] public section
namespace QuartetApprox.MinCut

namespace Flow
variable {α : Type*} [Fintype α] [DecidableEq α]

def grow (vertices : List α) (c : Capacity α) (f : Assignment α) (state : SearchState α) : SearchState α :=
  match nextEdge vertices c f state with
  | none => state
  | some (x,y) => advance state x y

theorem grow_good (vertices : List α) (c : Capacity α) (f : Assignment α) (s : α)
    (state : SearchState α) (good : GoodSearch c f s state) : GoodSearch c f s (grow vertices c f state) := by
  cases next : nextEdge vertices c f state with
  | none => simpa only [grow,next] using good
  | some e =>
    obtain ⟨x,y⟩ := e
    simpa only [grow,next] using advance_good vertices c f s state x y good next

theorem residualSearch_fixed (vertices : List α) (c : Capacity α) (f : Assignment α)
    (state : SearchState α) (closed : nextEdge vertices c f state=none) (fuel : Nat) :
    residualSearch vertices c f fuel state=state := by
  cases fuel <;> simp only [residualSearch,closed]

/-- Repeating an already closed search does nothing. Thus a fixed number of
literal growth iterations agrees with the original early-stopping recursion. -/
theorem residualSearch_step (vertices : List α) (c : Capacity α) (f : Assignment α)
    (state : SearchState α) (fuel : Nat) :
    residualSearch vertices c f (fuel+1) state=
      residualSearch vertices c f fuel (grow vertices c f state) := by
  cases next : nextEdge vertices c f state with
  | none => simp only [residualSearch,next,grow,residualSearch_fixed vertices c f state next fuel]
  | some e => obtain ⟨x,y⟩ := e; simp only [residualSearch,next,grow]

end Flow

namespace Word
open WordProgram

theorem storageBound_path (n W : Nat) : n*(2*n+1)≤ storageBound n W := by
  have hn : n≤n*(2*n+1) := Nat.le_mul_of_pos_right n (by omega)
  have hinner : 2*n+1≤2*(n*(2*n+1))+1 := by omega
  have h := Nat.mul_le_mul_left n hinner
  unfold storageBound
  omega

theorem advance_word_bounds {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (s : Fin n) (state : Flow.SearchState (Fin n)) (good : Flow.GoodSearch c f s state)
    (x y : Fin n) (next : Flow.nextEdge (List.finRange n) c f state=some (x,y))
    (W S : Nat) (big : storageBound n W≤S) :
    (encodeWord (nodeWord y)++stateWord state x).length≤S ∧
      (stateArray (Flow.advance state x y)).length≤S := by
  have advanced := Flow.advance_good (List.finRange n) c f s state x y good next
  constructor
  · have word := stateWord_length c f s (Flow.advance state x y) advanced y
    rw [stateWord_advance_self] at word
    exact word.trans ((storageBound_path n W).trans big)
  · have array := stateArray_length c f s (Flow.advance state x y) advanced
    have budget : n*(2*(n*(2*n+1))+1)≤ storageBound n W := by unfold storageBound; omega
    exact array.trans (budget.trans big)

def growTestProgram := branch (WordTest.program (14 : Fin 21))
  (fun q => chooseProgram PathAdvance.program (haltProgram 20) (q == .nonempty))
def growProgram := sequence sweepProgram growTestProgram
def growthWrites : Finset (Fin 21) := insert 2 (streamMutable rowWrites rowsSlots 3)

def GrowPost {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (state : Flow.SearchState (Fin n)) (S : Nat) (reference out : RegisterFile 20) : Prop :=
  StreamFrame growthWrites out reference ∧ WordBound S out ∧
    out 2=stateArray (Flow.grow (List.finRange n) c f state) ∧ out 14=[]

end Word
end QuartetApprox.MinCut
