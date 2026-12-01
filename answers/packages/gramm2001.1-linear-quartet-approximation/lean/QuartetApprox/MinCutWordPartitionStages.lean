module
public import QuartetApprox.MinCutWordPartitionLayout
@[expose] public section
namespace QuartetApprox.MinCut.Word.Partition
open WordProgram

theorem vertexStage_runs (vs : List Nat) (paths : List (List Bool)) (qs : List (Request Nat))
    (S : Nat) (r : RegisterFile 38) (small : WordBound S r)
    (vertices : r 0=Capacity.verticesWord vs) (requests : r 1=Capacity.requestsWord qs)
    (sourcePaths : r 2=encodeWords paths) (lengths : paths.length=vs.length) :
    vertexStage.Runs (100*(S+1)^2) r (VerticesReady vs paths qs S) := by
  obtain ⟨last,he,hp⟩ := PartitionVertex.program_runs_saved vertexSlots vertexSlots_injective vs paths S r
    (fun i => small (vertexSlots i)) vertices sourcePaths lengths
  refine ⟨last,he,⟨hp.1.trans vertices,?_,hp.2.1.trans sourcePaths,hp.2.2.1,hp.2.2.2.1,?_⟩⟩
  · exact (hp.2.2.2.2.2 1 (by decide)).trans requests
  · exact InitializeRepeat.framed_bound vertexSlots r last.registers S small hp.2.2.2.2.1 hp.2.2.2.2.2

theorem filterStage_runs (side : Bool) (vs : List Nat) (qs : List (Request Nat))
    (S : Nat) (r : RegisterFile 38) (small : WordBound S r)
    (vertices : r (verticesSlot side)=Capacity.verticesWord vs) (requests : r 1=Capacity.requestsWord qs) :
    (filterStage side).Runs (1050*(S+1)^3) r (fun final =>
      final (requestsSlot side)=Capacity.requestsWord (filterRequests vs qs) ∧
      (∀ j : Fin 39,j.val<16 → j≠requestsSlot side → final j=r j) ∧ WordBound S final) := by
  obtain ⟨copied,hcopy,pcopy⟩ := PartitionOps.copy_runs filterCopy filterCopy_injective S r small
  have query : copied.registers (filterSlots side 0)=Capacity.verticesWord vs := by
    cases side <;> simpa [pcopy.1,copyRegisters,filterCopy,filterSlots,verticesSlot] using vertices
  have source : copied.registers (filterSlots side 1)=Capacity.requestsWord qs := by
    simpa [pcopy.1,copyRegisters,filterCopy,filterSlots] using requests
  obtain ⟨last,hfilter,pf⟩ := PartitionFilter.program_runs_saved (filterSlots side) (filterSlots_injective side) vs qs S
    copied.registers (fun i => pcopy.2 (filterSlots side i)) query source
  have saved (j : Fin 39) (low : j.val<16) (hq : j≠requestsSlot side) : last.registers j=r j := by
    have cframe : copied.registers j=r j := by
      rw [pcopy.1]
      apply copyRegisters_frame filterCopy r j
      · intro h; have := congrArg Fin.val h; simp [filterCopy] at this; omega
      · intro h; have := congrArg Fin.val h; simp [filterCopy] at this; omega
    by_cases hv : j=verticesSlot side
    · subst j
      exact pf.1.trans cframe
    · apply Eq.trans _ cframe
      apply pf.2.2.2 j
      intro ⟨i,hi⟩
      cases side <;> fin_cases i <;> simp [filterSlots,verticesSlot,requestsSlot] at hi
      all_goals first | exact hv hi.symm | exact hq hi.symm | have hval := congrArg Fin.val hi; omega
  have bound : WordBound S last.registers := InitializeRepeat.framed_bound (filterSlots side) copied.registers last.registers S
    pcopy.2 pf.2.2.1 pf.2.2.2
  have hall := sequence_eval (copyProgram filterCopy) (PartitionFilter.program.mapRegisters (filterSlots side)) _ _ _ _ _ hcopy hfilter
  have whole : (filterStage side).Runs (10*(S+1)+1000*(S+1)^3+1) r (fun final =>
      final (requestsSlot side)=Capacity.requestsWord (filterRequests vs qs) ∧
      (∀ j : Fin 39,j.val<16 → j≠requestsSlot side → final j=r j) ∧ WordBound S final) := by
    refine ⟨last.mapState .second,?_,pf.2.1,saved,bound⟩
    simpa only [filterStage,WordProgram.sequence,WordConfig.mapState] using hall
  exact whole.mono (by nlinarith [Nat.zero_le (S^2),Nat.zero_le (S^3)])

theorem requestsStage_runs (vs : List Nat) (paths : List (List Bool)) (qs : List (Request Nat))
    (S : Nat) (r : RegisterFile 38) (ready : VerticesReady vs paths qs S r) :
    requestsStage.Runs (2200*(S+1)^3) r (RequestsReady vs paths qs S) := by
  obtain ⟨left,hl,pl⟩ := filterStage_runs true (selectVertices true vs paths) qs S r ready.small ready.left ready.requests
  have beforeRight : VerticesReady vs paths qs S left.registers := by
    refine ⟨?_,?_,?_,?_,?_,pl.2.2⟩
    · exact (pl.2.1 0 (by decide) (by decide)).trans ready.vertices
    · exact (pl.2.1 1 (by decide) (by decide)).trans ready.requests
    · exact (pl.2.1 2 (by decide) (by decide)).trans ready.pathCode
    · exact (pl.2.1 3 (by decide) (by decide)).trans ready.left
    · exact (pl.2.1 4 (by decide) (by decide)).trans ready.right
  obtain ⟨right,hr,pr⟩ := filterStage_runs false (selectVertices false vs paths) qs S left.registers beforeRight.small beforeRight.right beforeRight.requests
  have afterRight : RequestsReady vs paths qs S right.registers := by
    refine ⟨⟨?_,?_,?_,?_,?_,pr.2.2⟩,?_,pr.1⟩
    · exact (pr.2.1 0 (by decide) (by decide)).trans beforeRight.vertices
    · exact (pr.2.1 1 (by decide) (by decide)).trans beforeRight.requests
    · exact (pr.2.1 2 (by decide) (by decide)).trans beforeRight.pathCode
    · exact (pr.2.1 3 (by decide) (by decide)).trans beforeRight.left
    · exact (pr.2.1 4 (by decide) (by decide)).trans beforeRight.right
    · exact (pr.2.1 5 (by decide) (by decide)).trans pl.1
  have he := sequence_eval (filterStage true) (filterStage false) _ _ _ _ _ hl hr
  have whole : requestsStage.Runs (1050*(S+1)^3+1050*(S+1)^3+1) r (RequestsReady vs paths qs S) :=
    ⟨right.mapState .second,he,afterRight⟩
  exact whole.mono (by nlinarith [Nat.zero_le (S^2),Nat.zero_le (S^3)])

end QuartetApprox.MinCut.Word.Partition
