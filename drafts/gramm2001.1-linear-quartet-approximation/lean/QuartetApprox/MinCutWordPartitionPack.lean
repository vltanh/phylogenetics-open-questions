module
public import QuartetApprox.MinCutWordPartitionStages
@[expose] public section
namespace QuartetApprox.MinCut.Word.Partition
open WordProgram

theorem packStage_runs (side : Bool) (vs : List Nat) (qs : List (Request Nat)) (S : Nat)
    (r : RegisterFile 38) (small : WordBound S r)
    (vertices : r (verticesSlot side)=Capacity.verticesWord vs) (requests : r (requestsSlot side)=Capacity.requestsWord qs)
    (room : (childInput vs qs).length≤S) :
    (packStage side).Runs (55*(S+1)) r (fun final => final (childSlot side)=childInput vs qs ∧
      (∀ j : Fin 39,j.val<16 → j≠childSlot side → final j=r j) ∧ WordBound S final) := by
  obtain ⟨cleared,hc,pc⟩ := PartitionOps.clear_runs (childSlot side) S r small
  have qsource : cleared.registers (packRequestSlots side 0)=Capacity.requestsWord qs := by
    cases side <;> simpa [pc.1,packRequestSlots,requestsSlot,childSlot] using requests
  have qdest : cleared.registers (packRequestSlots side 1)=[] := by simp [pc.1,packRequestSlots]
  have qroom : (encodeWord (Capacity.requestsWord qs)).length+([] : List Bool).length≤S := by
    simp only [childInput,encodeWords_cons,encodeWords_nil,List.length_append,List.length_nil] at room
    simp only [List.length_nil,Nat.add_zero]
    omega
  obtain ⟨r1,h1,p1⟩ := PartitionPrepend.program_runs_saved (packRequestSlots side) (packRequestSlots_injective side)
    (Capacity.requestsWord qs) [] S cleared.registers (fun i => pc.2 (packRequestSlots side i)) qsource qdest qroom
  have b1 : WordBound S r1.registers := InitializeRepeat.framed_bound (packRequestSlots side) cleared.registers r1.registers S
    pc.2 p1.2.2.1 p1.2.2.2
  have vsource : r1.registers (packVertexSlots side 0)=Capacity.verticesWord vs := by
    have h := p1.2.2.2 (verticesSlot side) (by cases side <;> decide)
    change r1.registers (verticesSlot side)=_
    rw [h,pc.1]
    cases side <;> simpa [verticesSlot,childSlot] using vertices
  have vdest : r1.registers (packVertexSlots side 1)=encodeWord (Capacity.requestsWord qs) := by
    simpa [packVertexSlots,packRequestSlots] using p1.2.1
  have vroom : (encodeWord (Capacity.verticesWord vs)).length+(encodeWord (Capacity.requestsWord qs)).length≤S := by
    simpa [childInput] using room
  obtain ⟨last,h2,p2⟩ := PartitionPrepend.program_runs_saved (packVertexSlots side) (packVertexSlots_injective side)
    (Capacity.verticesWord vs) (encodeWord (Capacity.requestsWord qs)) S r1.registers (fun i => b1 (packVertexSlots side i)) vsource vdest vroom
  have saved (j : Fin 39) (low : j.val<16) (hout : j≠childSlot side) : last.registers j=r j := by
    have second : last.registers j=r1.registers j := by
      by_cases hv : j=verticesSlot side
      · subst j; exact p2.1
      · apply p2.2.2.2 j
        intro ⟨i,hi⟩
        cases side <;> fin_cases i <;> simp [packVertexSlots,verticesSlot,childSlot] at hi
        all_goals first | exact hv hi.symm | exact hout hi.symm | have hval := congrArg Fin.val hi; omega
    have first : r1.registers j=cleared.registers j := by
      by_cases hq : j=requestsSlot side
      · subst j; exact p1.1
      · apply p1.2.2.2 j
        intro ⟨i,hi⟩
        cases side <;> fin_cases i <;> simp [packRequestSlots,requestsSlot,childSlot] at hi
        all_goals first | exact hq hi.symm | exact hout hi.symm | have hval := congrArg Fin.val hi; omega
    exact second.trans (first.trans (by simp only [pc.1,Function.update_of_ne hout]))
  have bound : WordBound S last.registers := InitializeRepeat.framed_bound (packVertexSlots side) r1.registers last.registers S
    b1 p2.2.2.1 p2.2.2.2
  have hall := sequence_eval (clearProgram (childSlot side)) _ _ _ _ _ _ hc
    (sequence_eval (PartitionPrepend.program.mapRegisters (packRequestSlots side))
      (PartitionPrepend.program.mapRegisters (packVertexSlots side)) _ _ _ _ _ h1 h2)
  have whole : (packStage side).Runs (2*(S+1)+(25*(S+1)+25*(S+1)+1)+1) r (fun final =>
      final (childSlot side)=childInput vs qs ∧
      (∀ j : Fin 39,j.val<16 → j≠childSlot side → final j=r j) ∧ WordBound S final) := by
    refine ⟨last.mapState (fun q => .second (.second q)),?_,?_,saved,bound⟩
    · simpa only [packStage,WordProgram.sequence,WordConfig.mapState] using hall
    · simpa [childInput,packVertexSlots,WordConfig.mapState] using p2.2.1
  exact whole.mono (by omega)

theorem packPair_runs (vs : List Nat) (paths : List (List Bool)) (qs : List (Request Nat))
    (S : Nat) (r : RegisterFile 38) (ready : RequestsReady vs paths qs S r)
    (room : (childInput vs qs).length≤S) :
    packPair.Runs (120*(S+1)) r (fun final => final 0=r 0 ∧ final 1=r 1 ∧ final 2=r 2 ∧
      final 7=childInput (selectVertices true vs paths) (filterRequests (selectVertices true vs paths) qs) ∧
      final 8=childInput (selectVertices false vs paths) (filterRequests (selectVertices false vs paths) qs) ∧ WordBound S final) := by
  obtain ⟨left,hl,pl⟩ := packStage_runs true (selectVertices true vs paths) (filterRequests (selectVertices true vs paths) qs)
    S r ready.small ready.left ready.leftRequests ((child_length true vs paths qs).trans room)
  have rv : left.registers 4=Capacity.verticesWord (selectVertices false vs paths) :=
    (pl.2.1 4 (by decide) (by decide)).trans ready.right
  have rq : left.registers 6=Capacity.requestsWord (filterRequests (selectVertices false vs paths) qs) :=
    (pl.2.1 6 (by decide) (by decide)).trans ready.rightRequests
  obtain ⟨right,hr,pr⟩ := packStage_runs false (selectVertices false vs paths) (filterRequests (selectVertices false vs paths) qs)
    S left.registers pl.2.2 rv rq ((child_length false vs paths qs).trans room)
  have hall := sequence_eval (packStage true) (packStage false) _ _ _ _ _ hl hr
  have whole : packPair.Runs (55*(S+1)+55*(S+1)+1) r (fun final => final 0=r 0 ∧ final 1=r 1 ∧ final 2=r 2 ∧
      final 7=childInput (selectVertices true vs paths) (filterRequests (selectVertices true vs paths) qs) ∧
      final 8=childInput (selectVertices false vs paths) (filterRequests (selectVertices false vs paths) qs) ∧ WordBound S final) := by
    refine ⟨right.mapState .second,hall,?_,?_,?_,?_,pr.1,pr.2.2⟩
    · exact (pr.2.1 0 (by decide) (by decide)).trans (pl.2.1 0 (by decide) (by decide))
    · exact (pr.2.1 1 (by decide) (by decide)).trans (pl.2.1 1 (by decide) (by decide))
    · exact (pr.2.1 2 (by decide) (by decide)).trans (pl.2.1 2 (by decide) (by decide))
    · exact (pr.2.1 7 (by decide) (by decide)).trans pl.1
  exact whole.mono (by omega)

end QuartetApprox.MinCut.Word.Partition
