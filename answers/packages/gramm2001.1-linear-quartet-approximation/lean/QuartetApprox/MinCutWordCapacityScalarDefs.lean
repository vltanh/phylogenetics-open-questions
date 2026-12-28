module
public import QuartetApprox.MinCutWordCapacityBody
public import QuartetApprox.MachineWordSubroutine
@[expose] public section
namespace QuartetApprox.MinCut.Word.CapacityScalar
open WordProgram
set_option maxRecDepth 4000

inductive LoopState (Q : Type) where
  | loop | restore (b : Bool) | body (q : Q) | ret | halt
  deriving Fintype

def loopProgram : WordProgram 15 (LoopState (Control CapacityBody.program)) where
  start := .loop
  code q := match q with
    | .loop => .pop 4 .halt (.restore false) (.restore true)
    | .restore b => .push 4 b (.body CapacityBody.program.start)
    | .body q => match CapacityBody.program.code q with
      | .halt => .push 0 false .ret
      | cmd => cmd.mapState .body
    | .ret => .pop 0 .loop .loop .loop
    | .halt => .halt

def copySlots : Fin 3 → Fin 16 := ![2,4,14]
theorem copySlots_injective : Function.Injective copySlots := by decide
def program := sequence (clearProgram (3 : Fin 16)) (sequence (copyProgram copySlots) loopProgram)

theorem loop_empty (r : RegisterFile 15) (empty : r 4=[]) :
    loopProgram.eval 2 ⟨.loop,r⟩=some ⟨.halt,r⟩ := by simp [eval,step,loopProgram,empty]

theorem loop_nonempty (r : RegisterFile 15) (bits : r 4≠[]) (future : Nat) :
    loopProgram.eval (future+2) ⟨.loop,r⟩=
      loopProgram.eval future ⟨.body CapacityBody.program.start,r⟩ := by
  cases word : r 4 with
  | nil => exact False.elim (bits word)
  | cons b bs =>
    have hu : Function.update r (4 : Fin 16) (b::bs)=r := by rw [← word]; exact Function.update_eq_self _ _
    cases b <;> simp [eval,step,loopProgram,word,Function.update_idem,hu]

theorem loop_body (fuel : Nat) (r : RegisterFile 15) (final : WordConfig 15 (Control CapacityBody.program))
    (exec : CapacityBody.program.eval fuel ⟨CapacityBody.program.start,r⟩=some final) :
    ∃ cost,cost≤fuel+1 ∧ ∀ future,
      loopProgram.eval (cost+future) ⟨.body CapacityBody.program.start,r⟩=
        loopProgram.eval future ⟨.loop,final.registers⟩ := by
  exact subroutine_eval CapacityBody.program loopProgram LoopState.body .ret .loop 0
    (by intro q; simp only [loopProgram]; cases CapacityBody.program.code q <;> rfl) rfl fuel _ _ exec

theorem loop_runs (qs : List (Request Nat)) (S a b acc : Nat) (r : RegisterFile 15) (small : WordBound S r)
    (ha : r 0=List.replicate a true) (hb : r 1=List.replicate b true)
    (hacc : r 3=List.replicate acc true) (source : r 4=Capacity.requestsWord qs)
    (weight : acc+2*(qs.map Request.weight).sum≤S) :
    loopProgram.Runs (230*(S+1)*qs.length+2) r (fun final => final 0=r 0 ∧ final 1=r 1 ∧ final 2=r 2 ∧
      final 3=List.replicate (acc+Flow.requestCapacity qs a b) true ∧ final 4=[] ∧ WordBound S final) := by
  induction qs generalizing acc r with
  | nil =>
    have empty : r 4=[] := by simpa [Capacity.requestsWord] using source
    refine ⟨⟨.halt,r⟩,?_,rfl,rfl,rfl,?_,empty,small⟩
    · exact loop_empty r empty
    · simpa [Flow.requestCapacity] using hacc
  | cons q qs ih =>
    have one : acc+2*q.weight≤S := by simp only [List.map_cons,List.sum_cons] at weight; omega
    obtain ⟨first,hfirst,hp⟩ := CapacityBody.program_runs q qs S a b acc r small ha hb hacc source one
    have next : acc+Flow.singleCapacity q a b+2*(qs.map Request.weight).sum≤S := by
      have h := Capacity.single_capacity_le q a b
      simp only [List.map_cons,List.sum_cons] at weight
      omega
    obtain ⟨last,hlast,hq⟩ := ih (acc+Flow.singleCapacity q a b) first.registers hp.2.2.2.2.2
      (hp.1.trans ha) (hp.2.1.trans hb) hp.2.2.2.1 hp.2.2.2.2.1 next
    obtain ⟨cost,hcost,htrace⟩ := loop_body (220*(S+1)) r first hfirst
    have bits : r 4≠[] := by
      rw [source]
      intro he
      have hl := congrArg List.length he
      simp only [Capacity.requestsWord,List.map_cons,encodeWords_cons,List.length_append,encodeWord_length,List.length_nil] at hl
      omega
    have he := (loop_nonempty r bits (cost+(230*(S+1)*qs.length+2))).trans
      ((htrace (230*(S+1)*qs.length+2)).trans hlast)
    have hr : loopProgram.Runs (cost+(230*(S+1)*qs.length+2)+2) r (fun final =>
        final 0=r 0 ∧ final 1=r 1 ∧ final 2=r 2 ∧ final 3=List.replicate (acc+Flow.requestCapacity (q::qs) a b) true ∧
        final 4=[] ∧ WordBound S final) := by
      refine ⟨last,he,hq.1.trans hp.1,hq.2.1.trans hp.2.1,hq.2.2.1.trans hp.2.2.1,?_,hq.2.2.2.2.1,hq.2.2.2.2.2⟩
      simpa only [Capacity.request_capacity_cons,Nat.add_assoc] using hq.2.2.2.1
    exact hr.mono (by simp only [List.length_cons]; nlinarith)

end QuartetApprox.MinCut.Word.CapacityScalar
