module
public import QuartetApprox.MinCutWordPartitionFilterParse
public import QuartetApprox.MinCutWordPartitionFilterGate
public import QuartetApprox.MachineWordSubroutine
@[expose] public section
namespace QuartetApprox.MinCut.Word.PartitionFilter
open WordProgram

def body := sequence parse gate

theorem body_runs (vs : List Nat) (q : Request Nat) (tail : List (Request Nat))
    (acc : List Bool) (S : Nat) (r : RegisterFile 20) (small : WordBound S r)
    (vertices : r 0=Capacity.verticesWord vs) (requests : r 3=Capacity.requestsWord (q::tail)) (dest : r 20=acc)
    (room : (encodeWord (TreeWordLocalInput.requestWord q)).length+acc.length≤S) :
    body.Runs (700*(S+1)^2) r (Base vs q tail (nextAcc vs q acc) S) := by
  have h := runs_sequence parse gate (60*(S+1)) (600*(S+1)^2) r _
    ((parse_runs vs q tail acc S r small vertices requests dest).post (fun first hp => gate_runs vs q tail acc S first hp room))
  exact h.mono (by nlinarith [Nat.zero_le (S^2)])

inductive LoopState (Q : Type) where
  | loop | restore (b : Bool) | body (q : Q) | ret | halt
  deriving Fintype

def loopProgram : WordProgram 20 (LoopState (Control body)) where
  start := .loop
  code q := match q with
    | .loop => .pop 3 .halt (.restore false) (.restore true)
    | .restore b => .push 3 b (.body body.start)
    | .body q => match body.code q with
      | .halt => .push 0 false .ret
      | cmd => cmd.mapState .body
    | .ret => .pop 0 .loop .loop .loop
    | .halt => .halt

theorem loop_empty (r : RegisterFile 20) (empty : r 3=[]) :
    loopProgram.eval 2 ⟨.loop,r⟩=some ⟨.halt,r⟩ := by simp [eval,step,loopProgram,empty]

theorem loop_nonempty (r : RegisterFile 20) (bits : r 3≠[]) (future : Nat) :
    loopProgram.eval (future+2) ⟨.loop,r⟩=loopProgram.eval future ⟨.body body.start,r⟩ := by
  cases word : r 3 with
  | nil => exact False.elim (bits word)
  | cons b bs =>
    have hu : Function.update r (3 : Fin 21) (b::bs)=r := by rw [← word]; exact Function.update_eq_self _ _
    cases b <;> simp [eval,step,loopProgram,word,Function.update_idem,hu]

theorem loop_body (fuel : Nat) (r : RegisterFile 20) (final : WordConfig 20 (Control body))
    (exec : body.eval fuel ⟨body.start,r⟩=some final) :
    ∃ cost,cost≤fuel+1 ∧ ∀ future,
      loopProgram.eval (cost+future) ⟨.body body.start,r⟩=loopProgram.eval future ⟨.loop,final.registers⟩ := by
  exact subroutine_eval body loopProgram LoopState.body .ret .loop 0
    (by intro q; simp only [loopProgram]; cases body.code q <;> rfl) rfl fuel _ _ exec

theorem loop_runs (vs : List Nat) (qs : List (Request Nat)) (acc : List Bool) (S : Nat)
    (r : RegisterFile 20) (small : WordBound S r) (vertices : r 0=Capacity.verticesWord vs)
    (source : r 3=Capacity.requestsWord qs) (dest : r 20=acc)
    (room : acc.length+(Capacity.requestsWord qs).length≤S) :
    loopProgram.Runs (800*(S+1)^2*qs.length+2) r (fun final => final 0=r 0 ∧ final 3=[] ∧
      final 20=(Capacity.requestsWord (Partition.filterRequests vs qs)).reverse++acc ∧ WordBound S final) := by
  induction qs generalizing r acc with
  | nil =>
    have empty : r 3=[] := by simpa [Capacity.requestsWord] using source
    refine ⟨⟨.halt,r⟩,loop_empty r empty,rfl,empty,?_,small⟩
    simpa [Partition.filterRequests,Capacity.requestsWord] using dest
  | cons q qs ih =>
    have encLength : (Capacity.requestsWord (q::qs)).length=
        (encodeWord (TreeWordLocalInput.requestWord q)).length+(Capacity.requestsWord qs).length := by simp [Capacity.requestsWord]
    obtain ⟨first,hfirst,hp⟩ := body_runs vs q qs acc S r small vertices source dest (by omega)
    have nextRoom : (nextAcc vs q acc).length+(Capacity.requestsWord qs).length≤S := by
      simp only [nextAcc]
      split_ifs <;> (try simp only [List.length_append,List.length_reverse]) <;> omega
    obtain ⟨last,hlast,hq⟩ := ih (nextAcc vs q acc) first.registers hp.2.2.2.2.2 hp.1 hp.2.1 hp.2.2.2.2.1 nextRoom
    obtain ⟨cost,hcost,htrace⟩ := loop_body (700*(S+1)^2) r first hfirst
    have nonempty : r 3≠[] := by
      rw [source]; intro h
      have len := congrArg List.length h
      rw [encLength] at len
      simp only [encodeWord_length,List.length_nil] at len
      omega
    have he := (loop_nonempty r nonempty (cost+(800*(S+1)^2*qs.length+2))).trans
      ((htrace (800*(S+1)^2*qs.length+2)).trans hlast)
    have whole : loopProgram.Runs (cost+(800*(S+1)^2*qs.length+2)+2) r (fun final => final 0=r 0 ∧ final 3=[] ∧
        final 20=(Capacity.requestsWord (Partition.filterRequests vs (q::qs))).reverse++acc ∧ WordBound S final) := by
      refine ⟨last,he,hq.1.trans (hp.1.trans vertices.symm),hq.2.1,?_,hq.2.2.2⟩
      cases hw : Partition.withinLabels vs q <;>
        simpa [Partition.filterRequests,hw,nextAcc,Capacity.requestsWord,List.reverse_append,List.append_assoc] using hq.2.2.1
    exact whole.mono (by simp only [List.length_cons]; nlinarith [Nat.zero_le (S^2)])

end QuartetApprox.MinCut.Word.PartitionFilter
