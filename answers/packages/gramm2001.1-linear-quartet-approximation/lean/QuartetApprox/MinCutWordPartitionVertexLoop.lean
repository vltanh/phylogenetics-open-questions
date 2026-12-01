module
public import QuartetApprox.MinCutWordPartitionVertexBody
public import QuartetApprox.MachineWordSubroutine
@[expose] public section
namespace QuartetApprox.MinCut.Word.PartitionVertex
open WordProgram

inductive LoopState (Q : Type) where
  | loop | restore (b : Bool) | body (q : Q) | ret | halt
  deriving Fintype

def loopProgram : WordProgram 6 (LoopState (Control body)) where
  start := .loop
  code q := match q with
    | .loop => .pop 0 .halt (.restore false) (.restore true)
    | .restore b => .push 0 b (.body body.start)
    | .body q => match body.code q with
      | .halt => .push 0 false .ret
      | cmd => cmd.mapState .body
    | .ret => .pop 0 .loop .loop .loop
    | .halt => .halt

theorem loop_empty (r : RegisterFile 6) (empty : r 0=[]) :
    loopProgram.eval 2 ⟨.loop,r⟩=some ⟨.halt,r⟩ := by simp [eval,step,loopProgram,empty]

theorem loop_nonempty (r : RegisterFile 6) (bits : r 0≠[]) (future : Nat) :
    loopProgram.eval (future+2) ⟨.loop,r⟩=loopProgram.eval future ⟨.body body.start,r⟩ := by
  cases word : r 0 with
  | nil => exact False.elim (bits word)
  | cons b bs =>
    have hu : Function.update r (0 : Fin 7) (b::bs)=r := by rw [← word]; exact Function.update_eq_self _ _
    cases b <;> simp [eval,step,loopProgram,word,Function.update_idem,hu]

theorem loop_body (fuel : Nat) (r : RegisterFile 6) (final : WordConfig 6 (Control body))
    (exec : body.eval fuel ⟨body.start,r⟩=some final) :
    ∃ cost,cost≤fuel+1 ∧ ∀ future,
      loopProgram.eval (cost+future) ⟨.body body.start,r⟩=loopProgram.eval future ⟨.loop,final.registers⟩ := by
  exact subroutine_eval body loopProgram LoopState.body .ret .loop 0
    (by intro q; simp only [loopProgram]; cases body.code q <;> rfl) rfl fuel _ _ exec

theorem loop_runs (vs : List Nat) (paths : List (List Bool)) (left right : List Bool)
    (S : Nat) (r : RegisterFile 6) (small : WordBound S r)
    (source : r 0=Capacity.verticesWord vs) (pathSource : r 1=encodeWords paths)
    (lengths : paths.length=vs.length) (hl : r 5=left) (hr : r 6=right)
    (leftRoom : left.length+(Capacity.verticesWord vs).length≤S)
    (rightRoom : right.length+(Capacity.verticesWord vs).length≤S) :
    loopProgram.Runs (40*(S+1)*vs.length+2) r (fun final => final 0=[] ∧ final 1=[] ∧
      final 5=(Capacity.verticesWord (Partition.selectVertices true vs paths)).reverse++left ∧
      final 6=(Capacity.verticesWord (Partition.selectVertices false vs paths)).reverse++right ∧ WordBound S final) := by
  induction vs generalizing paths left right r with
  | nil =>
    have pe : paths=[] := List.eq_nil_of_length_eq_zero (by simpa using lengths)
    subst paths
    have se : r 0=[] := by simpa [Capacity.verticesWord] using source
    have psource : r 1=[] := by simpa [encodeWords_nil] using pathSource
    refine ⟨⟨.halt,r⟩,loop_empty r se,se,psource,?_,?_,small⟩
    · simpa [Partition.selectVertices,Capacity.verticesWord] using hl
    · simpa [Partition.selectVertices,Capacity.verticesWord] using hr
  | cons x xs ih =>
    cases paths with
    | nil => simp at lengths
    | cons p ps =>
      have lens : ps.length=xs.length := by simpa using lengths
      have encLength : (Capacity.verticesWord (x::xs)).length=
          (encodeWord (List.replicate x true)).length+(Capacity.verticesWord xs).length := by
        simp [Capacity.verticesWord]
      obtain ⟨first,hfirst,hp⟩ := body_runs x S xs p (encodeWords ps) left right r small source
        (by simpa only [encodeWords_cons] using pathSource) hl hr (by omega) (by omega)
      have nextLeftRoom : (nextLeft x p left).length+(Capacity.verticesWord xs).length≤S := by
        simp only [nextLeft]
        split_ifs <;> (try simp only [List.length_append,List.length_reverse]) <;> omega
      have nextRightRoom : (nextRight x p right).length+(Capacity.verticesWord xs).length≤S := by
        simp only [nextRight]
        split_ifs <;> (try simp only [List.length_append,List.length_reverse]) <;> omega
      obtain ⟨last,hlast,hq⟩ := ih ps (nextLeft x p left) (nextRight x p right) first.registers hp.2.2.2.2
        hp.1 hp.2.1 lens hp.2.2.1 hp.2.2.2.1 nextLeftRoom nextRightRoom
      obtain ⟨cost,hcost,htrace⟩ := loop_body (30*(S+1)) r first hfirst
      have nonempty : r 0≠[] := by
        rw [source]
        intro h
        have len := congrArg List.length h
        rw [encLength] at len
        simp only [encodeWord_length,List.length_nil] at len
        omega
      have he := (loop_nonempty r nonempty (cost+(40*(S+1)*xs.length+2))).trans
        ((htrace (40*(S+1)*xs.length+2)).trans hlast)
      have whole : loopProgram.Runs (cost+(40*(S+1)*xs.length+2)+2) r (fun final => final 0=[] ∧ final 1=[] ∧
          final 5=(Capacity.verticesWord (Partition.selectVertices true (x::xs) (p::ps))).reverse++left ∧
          final 6=(Capacity.verticesWord (Partition.selectVertices false (x::xs) (p::ps))).reverse++right ∧ WordBound S final) := by
        refine ⟨last,he,hq.1,hq.2.1,?_,?_,hq.2.2.2.2⟩
        · cases hb : Partition.leftBit p <;>
            simpa [Partition.selectVertices,hb,nextLeft,Capacity.verticesWord,List.reverse_append,List.append_assoc] using hq.2.2.1
        · cases hb : Partition.leftBit p <;>
            simpa [Partition.selectVertices,hb,nextRight,Capacity.verticesWord,List.reverse_append,List.append_assoc] using hq.2.2.2.1
      exact whole.mono (by simp only [List.length_cons]; nlinarith)

theorem loop_runs_saved {K : Nat} (slot : Fin 7 → Fin (K+1)) (hi : Function.Injective slot)
    (vs : List Nat) (paths : List (List Bool)) (left right : List Bool) (S : Nat) (r : RegisterFile K)
    (small : ∀ i : Fin 7,(r (slot i)).length≤S)
    (source : r (slot 0)=Capacity.verticesWord vs) (pathSource : r (slot 1)=encodeWords paths)
    (lengths : paths.length=vs.length) (hl : r (slot 5)=left) (hr : r (slot 6)=right)
    (leftRoom : left.length+(Capacity.verticesWord vs).length≤S)
    (rightRoom : right.length+(Capacity.verticesWord vs).length≤S) :
    (loopProgram.mapRegisters slot).Runs (40*(S+1)*vs.length+2) r (fun final => final (slot 0)=[] ∧ final (slot 1)=[] ∧
      final (slot 5)=(Capacity.verticesWord (Partition.selectVertices true vs paths)).reverse++left ∧
      final (slot 6)=(Capacity.verticesWord (Partition.selectVertices false vs paths)).reverse++right ∧
      (∀ i : Fin 7,(final (slot i)).length≤S) ∧ ∀ j,(¬∃ i,slot i=j) → final j=r j) := by
  let localFile : RegisterFile 6 := fun i => r (slot i)
  obtain ⟨final,he,hp⟩ := loop_runs vs paths left right S localFile small source pathSource lengths hl hr leftRoom rightRoom
  have hmap := eval_mapRegisters loopProgram slot hi r (40*(S+1)*vs.length+2) ⟨loopProgram.start,localFile⟩
  rw [he,Option.map_some] at hmap
  have embedded : Function.extend slot localFile r=r := extend_registerFile_self slot hi r
  refine ⟨final.mapRegisters slot r,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [WordProgram.mapRegisters,WordConfig.mapRegisters,embedded] using hmap
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hp.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hp.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hp.2.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hp.2.2.2.1
  · intro i; simpa only [WordConfig.mapRegisters,hi.extend_apply] using hp.2.2.2.2 i
  · intro j hj; exact Function.extend_apply' _ _ _ hj

theorem loopProgram_finite : Finite (Control loopProgram) := by infer_instance

end QuartetApprox.MinCut.Word.PartitionVertex
