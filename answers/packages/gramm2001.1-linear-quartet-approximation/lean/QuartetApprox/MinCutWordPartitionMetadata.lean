module
public import QuartetApprox.MinCutWordPartitionData
@[expose] public section
namespace QuartetApprox.MinCut.Word.Partition

theorem selectVertices_perm (vs : List Nat) (paths : List (List Bool)) (length : paths.length=vs.length) :
    (selectVertices true vs paths++selectVertices false vs paths).Perm vs := by
  induction vs generalizing paths with
  | nil => simp [selectVertices]
  | cons x xs ih =>
    cases paths with
    | nil => simp at length
    | cons p ps =>
      have ht : ps.length=xs.length := by simpa using length
      cases h : leftBit p with
      | true => simpa [selectVertices,h] using (ih ps ht).cons x
      | false =>
        have hp : (selectVertices true xs ps++x::selectVertices false xs ps).Perm (x::xs) :=
          List.perm_middle.trans ((ih ps ht).cons x)
        simpa [selectVertices,h] using hp

theorem selectedLabels_perm (vs : List Nat) (state : Flow.SearchState (Fin vs.length)) :
    (selectedLabels true vs state++selectedLabels false vs state).Perm vs :=
  selectVertices_perm vs _ (by simp)

theorem selectVertices_index_mem (side : Bool) (vs : List Nat) (paths : List (List Bool))
    (length : paths.length=vs.length) (i : Fin vs.length)
    (keep : leftBit (paths[i.val]'(by omega))=side) : vs[i]∈selectVertices side vs paths := by
  induction vs generalizing paths with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    cases paths with
    | nil => simp at length
    | cons p ps =>
      have ht : ps.length=xs.length := by simpa using length
      cases i using Fin.cases with
      | zero =>
        have hp : leftBit p=side := by simpa using keep
        simp [selectVertices,hp]
      | succ i =>
        have hi := ih ps ht i (by simpa using keep)
        change xs[i]∈selectVertices side (x::xs) (p::ps)
        by_cases hp : leftBit p=side
        · simpa only [selectVertices,hp,ite_true] using List.mem_cons_of_mem x hi
        · simpa only [selectVertices,hp,ite_false] using hi

theorem selectedLabels_index_mem (side : Bool) (vs : List Nat) (state : Flow.SearchState (Fin vs.length))
    (i : Fin vs.length) (keep : leftBit (stateWord state i)=side) : vs[i]∈selectedLabels side vs state := by
  exact selectVertices_index_mem side vs ((List.finRange vs.length).map (stateWord state)) (by simp) i (by simpa using keep)

theorem filterRequests_eq_restrict (vs : List Nat) (qs : List (Request Nat)) :
    filterRequests vs qs=MinCut.restrictRequests vs.toFinset qs := by
  unfold filterRequests MinCut.restrictRequests
  congr 1
  funext q
  simp [withinLabels,MinCut.within]

theorem selected_true_nonempty (vs : List Nat) (c : Flow.Capacity (Fin vs.length))
    (f : Flow.Assignment (Fin vs.length)) (s : Fin vs.length) (state : Flow.SearchState (Fin vs.length))
    (good : Flow.GoodSearch c f s state) (nonempty : (Flow.seen state).Nonempty) :
    selectedLabels true vs state≠[] := by
  obtain ⟨i,hi⟩ := nonempty
  have hn : state i≠none := by intro h; simp [Flow.seen,h] at hi
  have keep : leftBit (stateWord state i)=true := (state_leftBit c f s state good i).mpr hn
  have hm := selectedLabels_index_mem true vs state i keep
  intro he
  simpa [he] using hm

theorem selected_false_nonempty (vs : List Nat) (c : Flow.Capacity (Fin vs.length))
    (f : Flow.Assignment (Fin vs.length)) (s : Fin vs.length) (state : Flow.SearchState (Fin vs.length))
    (good : Flow.GoodSearch c f s state) (nonempty : (Flow.seen state)ᶜ.Nonempty) :
    selectedLabels false vs state≠[] := by
  obtain ⟨i,hi⟩ := nonempty
  have outside : i∉Flow.seen state := by simpa using hi
  have hn : state i=none := by
    cases h : state i with
    | none => rfl
    | some p => exact False.elim (outside (by simp [Flow.seen,h]))
  have keep : leftBit (stateWord state i)=false := (leftBit_false _).mpr
    ((stateWord_empty_iff c f s state good i).mpr hn)
  have hm := selectedLabels_index_mem false vs state i keep
  intro he
  simpa [he] using hm

end QuartetApprox.MinCut.Word.Partition
