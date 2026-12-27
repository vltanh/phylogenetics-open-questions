module
public import QuartetApprox.TreeWordInstallNode
public import QuartetApprox.MinCutWordStackPush
@[expose] public section
namespace QuartetApprox.TreeWordInstall.FixedProgram
open WordProgram MinCut.Word Fixed

def pushSlots : Fin 3 → Fin 16 := ![4,14,13]
def saveSlots : Fin 3 → Fin 16 := ![4,15,12]
def popSlots : Fin 3 → Fin 16 := ![14,3,13]
theorem pushSlots_injective : Function.Injective pushSlots := by decide
theorem saveSlots_injective : Function.Injective saveSlots := by decide
theorem popSlots_injective : Function.Injective popSlots := by decide

def forkTail (index : Nat) := sequence (copyProgram saveSlots)
  (sequence (StackRead.program popSlots) (sequence BuildFork.program (Node.program index)))
def leaf (x index : Nat) := sequence (Fetch.program 0 x) (sequence BuildLeaf.program (Node.program index))

def State : Tree Nat → Nat → Type
  | .tip x,index => Control (leaf x index)
  | .fork l r,index => SequenceState (State l (index+1))
      (SequenceState (Control (StackPush.program pushSlots))
        (SequenceState (State r (index+1+nodes l)) (Control (forkTail index))))

def program : (t : Tree Nat) → (index : Nat) → WordProgram 15 (State t index)
  | .tip x,index => leaf x index
  | .fork l r,index => sequence (program l (index+1))
      (sequence (StackPush.program pushSlots) (sequence (program r (index+1+nodes l)) (forkTail index)))

theorem state_finite (t : Tree Nat) (index : Nat) : Finite (State t index) := by
  induction t generalizing index with
  | tip x => dsimp only [State,leaf]; infer_instance
  | fork l r ihl ihr =>
    haveI := ihl (index+1)
    haveI := ihr (index+1+nodes l)
    haveI : Fintype (State l (index+1)) := Fintype.ofFinite _
    haveI : Fintype (State r (index+1+nodes l)) := Fintype.ofFinite _
    dsimp only [State,forkTail,StackPush.program,StackRead.program,Node.program,Fetch.program,Plug.program,BuildFork.program,BuildFork.tailProgram]
    infer_instance

theorem program_finite (t : Tree Nat) (index : Nat) : Finite (Control (program t index)) := state_finite t index

end QuartetApprox.TreeWordInstall.FixedProgram
