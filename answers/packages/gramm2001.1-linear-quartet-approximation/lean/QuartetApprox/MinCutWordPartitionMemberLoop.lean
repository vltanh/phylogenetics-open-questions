module
public import QuartetApprox.MinCutWordPartitionMemberBody
public import QuartetApprox.MachineWordSubroutine
@[expose] public section
namespace QuartetApprox.MinCut.Word.PartitionMember
open WordProgram

inductive LoopState (Q : Type) where
  | loop | restore (b : Bool) | body (q : Q) | ret | halt
  deriving Fintype

def loopProgram : WordProgram 8 (LoopState (Control body)) where
  start := .loop
  code q := match q with
    | .loop => .pop 3 .halt (.restore false) (.restore true)
    | .restore b => .push 3 b (.body body.start)
    | .body q => match body.code q with
      | .halt => .push 0 false .ret
      | cmd => cmd.mapState .body
    | .ret => .pop 0 .loop .loop .loop
    | .halt => .halt

def program := sequence (clearProgram (2 : Fin 9))
  (sequence (clearProgram (5 : Fin 9))
    (sequence (clearProgram (6 : Fin 9))
      (sequence (clearProgram (7 : Fin 9)) (sequence (copyProgram copySlots) loopProgram))))

theorem loop_empty (r : RegisterFile 8) (empty : r 3=[]) :
    loopProgram.eval 2 ⟨.loop,r⟩=some ⟨.halt,r⟩ := by simp [eval,step,loopProgram,empty]

theorem loop_nonempty (r : RegisterFile 8) (bits : r 3≠[]) (future : Nat) :
    loopProgram.eval (future+2) ⟨.loop,r⟩=loopProgram.eval future ⟨.body body.start,r⟩ := by
  cases word : r 3 with
  | nil => exact False.elim (bits word)
  | cons b bs =>
    have hu : Function.update r (3 : Fin 9) (b::bs)=r := by rw [← word]; exact Function.update_eq_self _ _
    cases b <;> simp [eval,step,loopProgram,word,Function.update_idem,hu]

theorem loop_body (fuel : Nat) (r : RegisterFile 8) (final : WordConfig 8 (Control body))
    (exec : body.eval fuel ⟨body.start,r⟩=some final) :
    ∃ cost,cost≤fuel+1 ∧ ∀ future,
      loopProgram.eval (cost+future) ⟨.body body.start,r⟩=loopProgram.eval future ⟨.loop,final.registers⟩ := by
  exact subroutine_eval body loopProgram LoopState.body .ret .loop 0
    (by intro q; simp only [loopProgram]; cases body.code q <;> rfl) rfl fuel _ _ exec

theorem loop_runs (xs : List Nat) (a acc S : Nat) (r : RegisterFile 8) (small : WordBound S r)
    (query : r 1=List.replicate a true) (hit : r 2=List.replicate acc true)
    (source : r 3=Capacity.verticesWord xs) (clean : Clean r) (room : acc+xs.length≤S) :
    loopProgram.Runs (100*(S+1)*xs.length+2) r (fun final => final 0=r 0 ∧ final 1=r 1 ∧
      final 2=List.replicate (acc+hitCount a xs) true ∧ final 3=[] ∧ Clean final ∧ WordBound S final) := by
  induction xs generalizing acc r with
  | nil =>
    have empty : r 3=[] := by simpa [Capacity.verticesWord] using source
    refine ⟨⟨.halt,r⟩,loop_empty r empty,rfl,rfl,?_,empty,clean,small⟩
    simpa [hitCount] using hit
  | cons x xs ih =>
    obtain ⟨first,hfirst,hp⟩ := body_runs x a acc S xs r small query hit source clean (by simp only [List.length_cons] at room; omega)
    have nextRoom : acc+(if a=x then 1 else 0)+xs.length≤S := by
      simp only [List.length_cons] at room
      split_ifs <;> omega
    obtain ⟨last,hlast,hq⟩ := ih (acc+(if a=x then 1 else 0)) first.registers hp.2.2.2.2.2
      (hp.2.1.trans query) hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 nextRoom
    obtain ⟨cost,hcost,htrace⟩ := loop_body (90*(S+1)) r first hfirst
    have bits : r 3≠[] := by
      rw [source]
      intro he
      have hl := congrArg List.length he
      simp only [Capacity.verticesWord,List.map_cons,encodeWords_cons,List.length_append,encodeWord_length,List.length_nil] at hl
      omega
    have he := (loop_nonempty r bits (cost+(100*(S+1)*xs.length+2))).trans
      ((htrace (100*(S+1)*xs.length+2)).trans hlast)
    have hr : loopProgram.Runs (cost+(100*(S+1)*xs.length+2)+2) r (fun final =>
        final 0=r 0 ∧ final 1=r 1 ∧ final 2=List.replicate (acc+hitCount a (x::xs)) true ∧ final 3=[] ∧
        Clean final ∧ WordBound S final) := by
      refine ⟨last,he,hq.1.trans hp.1,hq.2.1.trans hp.2.1,?_,hq.2.2.2.1,hq.2.2.2.2.1,hq.2.2.2.2.2⟩
      simpa only [hitCount,Nat.add_assoc] using hq.2.2.1
    exact hr.mono (by simp only [List.length_cons]; nlinarith)

end QuartetApprox.MinCut.Word.PartitionMember
