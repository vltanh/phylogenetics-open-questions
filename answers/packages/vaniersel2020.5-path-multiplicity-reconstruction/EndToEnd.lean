module
public import LocalVisits
public import MeetRecovery
@[expose] public section
namespace MultisetReconstruction

/-- One crossed core bridge, the diamonds on it, and the visit at its destination. -/
abbrev Crossing := Visit × ℕ
def asRun (c : Crossing) : Run := (⟨c.1.rank,by cases c.1 <;> decide⟩,c.2)
def withDiamonds : List Crossing → List Visit
  | [] => []
  | (v,t)::cs => List.replicate t .differentSides ++ v::withDiamonds cs

theorem expanded_rank (cs : List Crossing) :
    ((withDiamonds cs).map Visit.rank).sum =
      ((cs.map asRun).map (fun x=>x.1.val)).sum + 2*((cs.map asRun).map Prod.snd).sum := by
  induction cs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨v,t⟩
    simp only [withDiamonds,List.map_append,List.map_replicate,List.map_cons,List.sum_append,
      List.sum_replicate,List.sum_cons,asRun,Visit.rank,ih,nsmul_eq_mul]
    norm_cast
    omega

/-- The geometric premise identifies the actual list of visited marked blocks
with a leaf-to-leaf core path. No measured count or unknown run is read
by the decoder except through the path cardinalities in its input. -/
theorem recover_literal_row {V X E : Type} [Fintype X] [DecidableEq E]
    (G : SimpleGraph V) (tip : X → V) (paths : X → List E) (cost : E → ℕ)
    (r x : X) (atRoot : paths r = [])
    (decomposes : ∀ i j, ∃ cs : List Crossing,
      Traversal G (tip i) (tip j) (.junction::withDiamonds cs) ∧
      (lastRank 0 (cs.map asRun)).val = 0 ∧
      treeDistance cost (paths i) (paths j) = (weighted 0 (cs.map asRun)).sum)
    (positive : ∀ e∈paths x, 0<cost e) (vis : Visible paths x)
    (actual : List Run) (weights : (paths x).map cost = weighted 0 actual) :
    let D i j := 2*rankValue (Nat.card (Paths G (tip i) (tip j)))
    recoverPath 0 (gaps (meetingRows (D r) D x)) = some actual := by
  let D (i j : X) := 2*rankValue (Nat.card (Paths G (tip i) (tip j)))
  change recoverPath 0 (gaps (meetingRows (D r) D x)) = some actual
  have geom (i j : X) : D i j = treeDistance cost (paths i) (paths j) := by
    obtain ⟨cs,tr,last,eq⟩ := decomposes i j
    unfold D
    rw [literal_rank_metric tr,List.map_cons,List.sum_cons,Visit.rank,Nat.zero_add,expanded_rank,
      eq,rankMetric _ last]
  have metric : D = fun i j=>treeDistance cost (paths i) (paths j) := by funext i j;exact geom i j
  have root : D r = fun i=>depth cost (paths i) := by
    funext i
    rw [geom,atRoot]
    cases paths i <;> simp [treeDistance,shared,depth]
  rw [root,metric]
  exact recover_from_distances paths cost x positive vis actual weights

end MultisetReconstruction
