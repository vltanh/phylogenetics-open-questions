import SoftwiredCounting.Paths

namespace SoftwiredCounting

variable {n m : ℕ} (G : EdgeData n m)

/-- The union of the explicitly specified switching arcs is the original subdivided DAG. -/
def Arc (u v : Vertex n m) : Prop := ∃ a q, Step G a q u v

def reticulate : Vertex n m → Bool
  | .selector _ => true
  | .join _ => true
  | _ => false

/-- One simultaneous sampling time for all leaves; reticulation arcs have equal times. -/
def clock : Vertex n m → ℕ
  | .root => 0
  | .top _ i => if i.val = n then n + m + 3 else i.val + 1
  | .selector i => i.val + 1
  | .track _ j => if j.val = m then n + m + 3 else n + j.val + 2
  | .join e => n + e.val + 2
  | .edge _ => n + m + 3

def rank (v : Vertex n m) : ℕ := 2 * clock v + if reticulate v then 1 else 0

theorem leaf_clock (l : Label n m) : clock (leafVertex l) = n + m + 3 := by
  cases l <;> simp [clock, leafVertex]

theorem step_clock {a : Fin n → Bool} {q : Fin m → Bool} {u v : Vertex n m}
    (h : Step G a q u v) :
    (reticulate v = true → clock u = clock v ∧ reticulate u = false) ∧
    (reticulate v = false → clock u < clock v) := by
  cases h with
  | rootTop b =>
      simp only [reticulate, Bool.false_eq_true, false_implies, true_and, forall_const]
      simp only [clock, Fin.val_zero]
      split_ifs <;> omega
  | topNext b i =>
      have hi := i.isLt
      simp only [reticulate, Bool.false_eq_true, false_implies, true_and, forall_const]
      simp only [clock, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
  | topSelector i =>
      have hi := i.isLt
      simp [reticulate, clock, Nat.ne_of_lt hi]
  | selectorTrack i =>
      have hi := i.isLt
      simp only [reticulate, Bool.false_eq_true, false_implies, true_and, forall_const]
      simp only [clock, Fin.val_zero]
      split_ifs <;> omega
  | trackNext i e =>
      have he := e.isLt
      simp only [reticulate, Bool.false_eq_true, false_implies, true_and, forall_const]
      simp only [clock, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
  | trackJoin e =>
      have he := e.isLt
      simp [reticulate, clock, Nat.ne_of_lt he]
  | joinLeaf e =>
      have he := e.isLt
      simp [reticulate, clock]
      omega

theorem arc_clock {u v : Vertex n m} (h : Arc G u v) :
    (reticulate v = true → clock u = clock v ∧ reticulate u = false) ∧
    (reticulate v = false → clock u < clock v) := by
  rcases h with ⟨a, q, h⟩
  exact step_clock G h

theorem arc_clock_le {u v : Vertex n m} (h : Arc G u v) : clock u ≤ clock v := by
  have hc := arc_clock G h
  cases hv : reticulate v
  · exact (hc.2 hv).le
  · exact (hc.1 hv).1.le

theorem arc_rank_lt {u v : Vertex n m} (h : Arc G u v) : rank u < rank v := by
  have hc := arc_clock G h
  cases hv : reticulate v
  · have ht := hc.2 hv
    cases hu : reticulate u <;> simp [rank, hu, hv] <;> omega
  · obtain ⟨ht, hu⟩ := hc.1 hv
    simp [rank, hu, hv, ht]

theorem path_clock_le {u v : Vertex n m} (h : Relation.ReflTransGen (Arc G) u v) :
    clock u ≤ clock v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans (arc_clock_le G hstep)

theorem path_rank_le {u v : Vertex n m} (h : Relation.ReflTransGen (Arc G) u v) :
    rank u ≤ rank v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans (arc_rank_lt G hstep).le

theorem nonempty_path_rank_lt {u v : Vertex n m} (h : Relation.TransGen (Arc G) u v) :
    rank u < rank v := by
  induction h with
  | single h => exact arc_rank_lt G h
  | tail _ hstep ih => exact ih.trans (arc_rank_lt G hstep)

theorem acyclic (v : Vertex n m) : ¬ Relation.TransGen (Arc G) v v := by
  intro h
  exact (lt_irrefl _ (nonempty_path_rank_lt G h))

/-- A total candidate predecessor for tree vertices; no incoming edge is asserted by this function. -/
def treePredecessor : Vertex n m → Option (Vertex n m)
  | .top b i => if h : i.val = 0 then some .root
      else some (.top b ⟨i.val - 1, by have := i.isLt; omega⟩)
  | .track v j => if h : j.val = 0 then some (.selector v)
      else some (.track v ⟨j.val - 1, by have := j.isLt; omega⟩)
  | .edge e => some (.join e)
  | _ => none

theorem arc_tree_predecessor {u v : Vertex n m} (h : Arc G u v)
    (ht : reticulate v = false) : treePredecessor v = some u := by
  rcases h with ⟨a, q, h⟩
  cases h with
  | rootTop b => simp [treePredecessor]
  | topNext b i =>
      simp [treePredecessor, Fin.ext_iff]
  | topSelector i => simp [reticulate] at ht
  | selectorTrack i => simp [treePredecessor]
  | trackNext i e =>
      simp [treePredecessor, Fin.ext_iff]
  | trackJoin e => simp [reticulate] at ht
  | joinLeaf e => rfl

theorem tree_parent_unique {u w v : Vertex n m} (hu : Arc G u v) (hw : Arc G w v)
    (ht : reticulate v = false) : u = w := by
  exact Option.some.inj ((arc_tree_predecessor G hu ht).symm.trans
    (arc_tree_predecessor G hw ht))

/-- Every spine location has at most one candidate reticulation child. -/
def reticulationChild : Vertex n m → Option (Vertex n m)
  | .top _ i => if h : i.val < n then some (.selector ⟨i.val, h⟩) else none
  | .track _ j => if h : j.val < m then some (.join ⟨j.val, h⟩) else none
  | _ => none

theorem arc_reticulation_child {u v : Vertex n m} (h : Arc G u v)
    (ht : reticulate v = true) : reticulationChild u = some v := by
  rcases h with ⟨a, q, h⟩
  cases h with
  | rootTop b => simp [reticulate] at ht
  | topNext b i => simp [reticulate] at ht
  | topSelector i => simp [reticulationChild, i.isLt]
  | selectorTrack i => simp [reticulate] at ht
  | trackNext i e => simp [reticulate] at ht
  | trackJoin e => simp [reticulationChild, e.isLt]
  | joinLeaf e => simp [reticulate] at ht

theorem reticulate_child_unique {u v w : Vertex n m} (hv : Arc G u v) (hw : Arc G u w)
    (htv : reticulate v = true) (htw : reticulate w = true) : v = w := by
  exact Option.some.inj ((arc_reticulation_child G hv htv).symm.trans
    (arc_reticulation_child G hw htw))

/-- No arc can be bypassed by a directed route beginning with another child. -/
theorem no_shortcut {u v w : Vertex n m} (huv : Arc G u v) (huw : Arc G u w)
    (hne : w ≠ v) : ¬ Relation.ReflTransGen (Arc G) w v := by
  intro hpath
  cases hv : reticulate v
  · rcases hpath.cases_tail with hzero | ⟨p, hwp, hpv⟩
    · exact hne hzero.symm
    · have hpu : p = u := tree_parent_unique G hpv huv hv
      have hle := path_rank_le G hwp
      have hlt := arc_rank_lt G huw
      rw [hpu] at hle
      omega
  · have hw : reticulate w = false := by
      cases hw : reticulate w
      · rfl
      · exact False.elim (hne (reticulate_child_unique G huw huv hw hv))
    have hclock := (arc_clock G huv).1 hv
    have hstrict := (arc_clock G huw).2 hw
    have hle := path_clock_le G hpath
    omega

end SoftwiredCounting
