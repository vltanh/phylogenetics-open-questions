module
public import QuartetApprox.MinCutWordForest
@[expose] public section
namespace QuartetApprox.MinCut.Word.DepthFirst
open WordProgram
variable {K : Nat} {Q : Type}

inductive State (Q : Type) where
  | loop | restore (bit : Bool) | body (q : Q) | ret | halt
  deriving Fintype

/-- The agenda is an actual encoded word list. A nonempty agenda invokes
one fixed finite body; an empty agenda halts. The return shim preserves0. -/
def program (P : WordProgram K Q) (agenda : Fin (K+1)) : WordProgram K (State Q) where
  start := .loop
  code q := match q with
    | .loop => .pop agenda .halt (.restore false) (.restore true)
    | .restore bit => .push agenda bit (.body P.start)
    | .body q => match P.code q with
      | .halt => .push 0 false .ret
      | cmd => cmd.mapState .body
    | .ret => .pop 0 .loop .loop .loop
    | .halt => .halt

def Code (agenda output : Fin (K+1)) (ps : List Problem) (acc : List Bool) (r : RegisterFile K) : Prop :=
  r agenda=Forest.wire ps ∧ r output=acc

theorem eval_empty (P : WordProgram K Q) (agenda : Fin (K+1)) (r : RegisterFile K) (empty : r agenda=[]) :
    (program P agenda).eval 2 ⟨.loop,r⟩=some ⟨.halt,r⟩ := by
  simp [eval,step,program,empty]

theorem eval_nonempty (P : WordProgram K Q) (agenda : Fin (K+1)) (r : RegisterFile K)
    (nonempty : r agenda≠[]) (future : Nat) :
    (program P agenda).eval (future+2) ⟨.loop,r⟩=(program P agenda).eval future ⟨.body P.start,r⟩ := by
  cases word : r agenda with
  | nil => exact False.elim (nonempty word)
  | cons bit bits =>
    have hu : Function.update r agenda (bit::bits)=r := by rw [← word]; exact Function.update_eq_self _ _
    cases bit <;> simp [eval,step,program,word,Function.update_idem,hu]

theorem eval_body (P : WordProgram K Q) (agenda : Fin (K+1)) (fuel : Nat)
    (r : RegisterFile K) (last : WordConfig K Q) (exec : P.eval fuel ⟨P.start,r⟩=some last) :
    ∃ cost,cost≤fuel+1 ∧ ∀ future,(program P agenda).eval (cost+future) ⟨.body P.start,r⟩=
      (program P agenda).eval future ⟨.loop,last.registers⟩ := by
  exact subroutine_eval P (program P agenda) State.body .ret .loop 0
    (by intro q; simp only [program]; cases P.code q <;> rfl) rfl fuel _ _ exec

end QuartetApprox.MinCut.Word.DepthFirst
