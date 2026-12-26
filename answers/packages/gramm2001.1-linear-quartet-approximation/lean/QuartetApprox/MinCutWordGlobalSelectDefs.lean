module
public import QuartetApprox.MinCutWordGlobalData
@[expose] public section
namespace QuartetApprox.MinCut.Word.Global
open WordProgram

def saveSlots : Fin 6 → Fin 40 := ![2,25,32,33,34,16]
theorem saveSlots_injective : Function.Injective saveSlots := by decide
def compareSlots : Fin 5 → Fin 40 := ![25,33,6,7,8]
theorem compareSlots_injective : Function.Injective compareSlots := by decide
def saveProgram := GlobalSave.program.mapRegisters saveSlots
def compareProgram := compareGuard compareSlots .lt saveProgram (haltProgram 39)
def selectProgram := branch (WordTest.program (34 : Fin 40))
  (fun q => chooseProgram compareProgram saveProgram (q == .nonempty))
def selectWrites : Finset (Fin 40) := {6,7,8,16,32,33,34}

def BestWords {n : Nat} (best : Option (Pick n)) (r : RegisterFile 39) : Prop :=
  match best with
  | none => r 34=[]
  | some p => r 34=[true] ∧ r 32=stateArray p.state ∧ r 33=List.replicate p.value true

def chosen {n : Nat} (old : Option (Pick n)) (next : Pick n) : Pick n :=
  match old with
  | none => next
  | some old => if next.value<old.value then next else old

theorem runs_save {n : Nat} (next : Pick n) (r : RegisterFile 39) (S : Nat)
    (size : WordBound S r) (positive : 1≤S) (paths : r 2=stateArray next.state)
    (value : r 25=List.replicate next.value true) :
    saveProgram.Runs (30*(S+1)) r (fun out => StreamFrame selectWrites out r ∧ WordBound S out ∧
      BestWords (some next) out) := by
  have run := GlobalSave.program_runs_saved saveSlots saveSlots_injective r S size positive
  exact run.post (fun out hp => by
    refine ⟨?_,hp.2.2.2.2.2.1,?_,?_,?_⟩
    · intro j hj
      have outside : ∀ j : Fin 40,j∉selectWrites → j=saveSlots 0 ∨ j=saveSlots 1 ∨ (¬∃ i,saveSlots i=j) := by decide
      rcases outside j hj with rfl | rfl | hout
      · exact hp.1
      · exact hp.2.1
      · exact hp.2.2.2.2.2.2 j hout
    · simpa only [show saveSlots 4=(34 : Fin 40) by decide] using hp.2.2.2.2.1
    · simpa only [show saveSlots 2=(32 : Fin 40) by decide,show saveSlots 0=(2 : Fin 40) by decide] using hp.2.2.1.trans paths
    · simpa only [show saveSlots 3=(33 : Fin 40) by decide,show saveSlots 1=(25 : Fin 40) by decide] using hp.2.2.2.1.trans value)

theorem compared_frame (a b : Nat) (r : RegisterFile 39) :
    StreamFrame selectWrites (UnaryCompare.compareRegisters compareSlots a b r) r := by
  intro j hj
  have outside : ∀ j : Fin 40,j∉selectWrites → j≠compareSlots 2 ∧ j≠compareSlots 3 ∧ j≠compareSlots 4 := by decide
  have hout := outside j hj
  exact UnaryCompare.compareRegisters_frame compareSlots a b r j hout.1 hout.2.1 hout.2.2

theorem compared_fixed (a b : Nat) (r : RegisterFile 39) (j : Fin 40)
    (hj : j∈({2,25,32,33,34} : Finset (Fin 40))) :
    UnaryCompare.compareRegisters compareSlots a b r j=r j := by
  have outside : ∀ j : Fin 40,j∈({2,25,32,33,34} : Finset (Fin 40)) →
      j≠compareSlots 2 ∧ j≠compareSlots 3 ∧ j≠compareSlots 4 := by decide
  have hout := outside j hj
  exact UnaryCompare.compareRegisters_frame compareSlots a b r j hout.1 hout.2.1 hout.2.2

end QuartetApprox.MinCut.Word.Global
