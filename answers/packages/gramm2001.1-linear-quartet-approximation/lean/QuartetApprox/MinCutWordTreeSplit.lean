module
public import QuartetApprox.MinCutWordProblem
public import QuartetApprox.MinCutWordPartitionMetadata
@[expose] public section
namespace QuartetApprox.MinCut.Word.TreeSplit

def child (side : Bool) (parent : Problem) (state : Flow.SearchState (Fin parent.vertices.length)) : Problem :=
  let vs := Partition.selectedLabels side parent.vertices state
  ⟨vs,Partition.filterRequests vs parent.requests⟩

theorem selected_disjoint (vs : List Nat) (unique : vs.Nodup) (state : Flow.SearchState (Fin vs.length)) :
    List.Disjoint (Partition.selectedLabels true vs state) (Partition.selectedLabels false vs state) :=
  List.disjoint_of_nodup_append ((Partition.selectedLabels_perm vs state).nodup_iff.mpr unique)

theorem selected_true_index (vs : List Nat) (unique : vs.Nodup) (c : Flow.Capacity (Fin vs.length))
    (f : Flow.Assignment (Fin vs.length)) (s : Fin vs.length) (state : Flow.SearchState (Fin vs.length))
    (good : Flow.GoodSearch c f s state) (i : Fin vs.length) :
    vs[i]∈Partition.selectedLabels true vs state ↔ i∈Flow.seen state := by
  cases hi : state i with
  | none =>
    have empty : stateWord state i=[] := (stateWord_empty_iff c f s state good i).mpr hi
    have keep : Partition.leftBit (stateWord state i)=false := (Partition.leftBit_false _).mpr empty
    have rightMem := Partition.selectedLabels_index_mem false vs state i keep
    have hd := selected_disjoint vs unique state
    constructor
    · intro leftMem
      exact False.elim ((List.disjoint_iff_ne.mp hd vs[i] leftMem vs[i] rightMem) rfl)
    · intro seen
      simp [Flow.seen,hi] at seen
  | some p =>
    have keep : Partition.leftBit (stateWord state i)=true :=
      (Partition.state_leftBit c f s state good i).mpr (by simp [hi])
    have leftMem := Partition.selectedLabels_index_mem true vs state i keep
    have seen : i∈Flow.seen state := by simp [Flow.seen,hi]
    exact iff_of_true leftMem seen

theorem selected_true_set (vs : List Nat) (unique : vs.Nodup) (c : Flow.Capacity (Fin vs.length))
    (f : Flow.Assignment (Fin vs.length)) (s : Fin vs.length) (state : Flow.SearchState (Fin vs.length))
    (good : Flow.GoodSearch c f s state) :
    (Partition.selectedLabels true vs state).toFinset=Labels.push vs (Flow.seen state) := by
  ext x
  constructor
  · intro hx
    have member := List.mem_toFinset.mp hx
    have inParent := (Partition.selectedLabels_sublist true vs state).subset member
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp inParent
    have label : vs[i]=x := hi
    have indexMem : i∈Flow.seen state := (selected_true_index vs unique c f s state good i).mp
      (by simpa only [label] using member)
    exact Finset.mem_image.mpr ⟨i,indexMem,label⟩
  · intro hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr ((selected_true_index vs unique c f s state good i).mpr hi)

theorem child_valid (side : Bool) (parent : Problem) (valid : parent.Valid)
    (state : Flow.SearchState (Fin parent.vertices.length))
    (nonempty : Partition.selectedLabels side parent.vertices state≠[]) : (child side parent state).Valid := by
  let vs := Partition.selectedLabels side parent.vertices state
  refine ⟨(Partition.selectedLabels_sublist side parent.vertices state).nodup valid.unique,nonempty,?_,?_⟩
  · intro q hq
    exact valid.proper q (List.mem_filter.mp hq).1
  · intro q hq x hx
    have covered := Partition.filterRequests_covered vs parent.requests q hq
    simp at hx
    rcases hx with rfl | rfl | rfl
    · exact covered.1
    · exact covered.2.1
    · exact covered.2.2

theorem child_wire (side : Bool) (parent : Problem) (state : Flow.SearchState (Fin parent.vertices.length)) :
    (child side parent state).wire.length≤parent.wire.length := by
  simpa only [child,Problem.wire,LocalBounds.inputWord,Partition.childInput,Partition.selectedLabels] using
    Partition.child_length side parent.vertices ((List.finRange parent.vertices.length).map (stateWord state)) parent.requests

theorem certificate (parent : Problem) (valid : parent.Valid)
    (f : Flow.Assignment (Fin parent.vertices.length)) (s : Fin parent.vertices.length)
    (state : Flow.SearchState (Fin parent.vertices.length)) (good : Flow.GoodSearch (Capacity.capacity parent.vertices parent.requests) f s state)
    (left : (Flow.seen state).Nonempty) (right : (Flow.seen state)ᶜ.Nonempty)
    (minimum : ∀ B : Finset (Fin parent.vertices.length),B.Nonempty → Bᶜ.Nonempty →
      Flow.cutCapacity (Capacity.capacity parent.vertices parent.requests) (Flow.seen state)≤
        Flow.cutCapacity (Capacity.capacity parent.vertices parent.requests) B) :
    parent.Split (child true parent state) (child false parent state) := by
  have leftNonempty := Partition.selected_true_nonempty parent.vertices _ f s state good left
  have rightNonempty := Partition.selected_false_nonempty parent.vertices _ f s state good right
  refine ⟨child_valid true parent valid state leftNonempty,child_valid false parent valid state rightNonempty,
    Partition.selectedLabels_perm parent.vertices state,?_,?_,?_⟩
  · change Labels.Minimum parent.vertices parent.requests (Partition.selectedLabels true parent.vertices state).toFinset
    rw [selected_true_set parent.vertices valid.unique _ f s state good]
    exact Labels.minimum_push parent.vertices valid.unique s parent.requests valid.covered (Flow.seen state) left right minimum
  · exact Partition.filterRequests_eq_restrict _ _
  · exact Partition.filterRequests_eq_restrict _ _

end QuartetApprox.MinCut.Word.TreeSplit
