module
public import QuartetApprox.MinCutWordAugmentEdge
public import QuartetApprox.MinCutWordAugmentRead
public import QuartetApprox.MachineWordSubroutine
@[expose] public section
namespace QuartetApprox.MinCut.Word.AugmentPath
open WordProgram

def edgeSlots : Fin 11 → Fin 12 := fun i => ⟨i.val,by omega⟩
theorem edgeSlots_injective : Function.Injective edgeSlots := by
  intro i j h
  exact Fin.ext (congrArg (fun i : Fin 12 => i.val) h)
def readHeadSlots : Fin 2 → Fin 12 := ![11,2]
def readNextSlots : Fin 2 → Fin 12 := ![11,1]
def copyNextSlots : Fin 3 → Fin 12 := ![1,2,10]
theorem readHeadSlots_injective : Function.Injective readHeadSlots := by decide
theorem readNextSlots_injective : Function.Injective readNextSlots := by decide
theorem copyNextSlots_injective : Function.Injective copyNextSlots := by decide

def readHead := AugmentRead.program readHeadSlots
def readNext := AugmentRead.program readNextSlots
def edgeProgram := AugmentEdge.program.mapRegisters edgeSlots
def copyNext := copyProgram copyNextSlots
def body := sequence readNext (sequence edgeProgram copyNext)

inductive LoopState (Q : Type) where
  | loop | restore (b : Bool) | body (q : Q) | ret | halt
  deriving Fintype

/-- Consume the saved reverse path one actual encoded vertex at a time.
Each body call performs one concrete forward/reverse matrix update. -/
def loopProgram : WordProgram 11 (LoopState (Control body)) where
  start := .loop
  code q := match q with
    | .loop => .pop 11 .halt (.restore false) (.restore true)
    | .restore b => .push 11 b (.body body.start)
    | .body q => match body.code q with
      | .halt => .push 0 false .ret
      | cmd => cmd.mapState .body
    | .ret => .pop 0 .loop .loop .loop
    | .halt => .halt

def program := sequence readHead loopProgram

theorem loop_empty (r : RegisterFile 11) (empty : r 11=[]) :
    loopProgram.eval 2 ⟨.loop,r⟩=some ⟨.halt,r⟩ := by
  simp [eval,step,loopProgram,empty]

theorem loop_nonempty (r : RegisterFile 11) (bits : r 11≠[]) (future : Nat) :
    loopProgram.eval (future+2) ⟨.loop,r⟩=
      loopProgram.eval future ⟨.body body.start,r⟩ := by
  cases word : r 11 with
  | nil => exact False.elim (bits word)
  | cons b bs =>
    have hu : Function.update r (11 : Fin 12) (b::bs)=r := by
      rw [← word]
      exact Function.update_eq_self _ _
    cases b <;> simp [eval,step,loopProgram,word,Function.update_idem,hu]

theorem loop_body (fuel : Nat) (r : RegisterFile 11) (final : WordConfig 11 (Control body))
    (exec : body.eval fuel ⟨body.start,r⟩=some final) :
    ∃ cost,cost≤fuel+1 ∧ ∀ future,
      loopProgram.eval (cost+future) ⟨.body body.start,r⟩=
        loopProgram.eval future ⟨.loop,final.registers⟩ := by
  exact subroutine_eval body loopProgram LoopState.body .ret .loop 0
    (by intro q; simp only [loopProgram]; cases body.code q <;> rfl) rfl fuel _ _ exec

theorem program_finite : Finite (Control program) := by
  letI : Finite (Control AugmentEdge.program) := AugmentEdge.program_finite
  letI : Fintype (Control AugmentEdge.program) := Fintype.ofFinite _
  letI : Fintype (Control body) := by
    change Fintype (SequenceState (SequenceState Bool WordReadState)
      (SequenceState (Control AugmentEdge.program) (Control (copyProgram copyNextSlots))))
    infer_instance
  change Finite (SequenceState (SequenceState Bool WordReadState) (LoopState (Control body)))
  infer_instance

end QuartetApprox.MinCut.Word.AugmentPath
