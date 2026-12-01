import Std

/-! A vertex of a finite DAG is named by its position in a topological
ordering. A path partition is represented by the last vertex of each path. -/
namespace PathColors

variable {V C : Type}

def Mono (arc : V → V → Prop) (color : V → C) (u v : V) : Prop :=
  arc u v ∧ color u = color v

def Sink (arc : V → V → Prop) (u : V) : Prop := ∀ v, ¬arc u v

def OnePred (edge : V → V → Prop) : Prop :=
  ∀ ⦃x y z⦄, edge x z → edge y z → x = y

def OneSucc (edge : V → V → Prop) : Prop :=
  ∀ ⦃x y z⦄, edge x y → edge x z → y = z

structure Local (arc : V → V → Prop) (color : V → C) : Prop where
  pred : OnePred (Mono arc color)
  succ : OneSucc (Mono arc color)
  continues : ∀ ⦃u v⦄, arc u v → ∃ w, Mono arc color u w

inductive Reach (edge : V → V → Prop) : V → V → Prop where
  | nil (u) : Reach edge u u
  | cons {u v t} : edge u v → Reach edge v t → Reach edge u t

theorem Reach.mapEdges {e f : V → V → Prop}
    (h : ∀ ⦃u v⦄, e u v → f u v) {u v} (p : Reach e u v) : Reach f u v := by
  induction p with
  | nil => exact .nil _
  | cons a _ ih => exact .cons (h a) ih

theorem Reach.sameColor {arc : V → V → Prop} {c : V → C} {u v}
    (p : Reach (Mono arc c) u v) : c u = c v := by
  induction p with
  | nil => rfl
  | cons a _ ih => exact a.2.trans ih

/-- In a subgraph of outdegree at most one, two reachable sinks agree. -/
theorem unique_end {e : V → V → Prop} (hs : OneSucc e)
    {u x y} (p : Reach e u x) (q : Reach e u y)
    (hx : Sink e x) (hy : Sink e y) : x = y := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons a _ => exact False.elim (hx _ a)
  | cons a _ ih =>
    cases q with
    | nil => exact False.elim (hy _ a)
    | cons b rest =>
      cases hs a b
      exact ih rest hx

/-- The fiber of each used endpoint is connected by induced arcs, with
in/out degrees at most one, and its last vertex is an original sink. -/
structure LeafPathPartition (arc : V → V → Prop) where
  last : V → V
  sink : ∀ v, Sink arc (last v)
  reaches : ∀ v, Reach (Mono arc last) v (last v)
  pred : OnePred (Mono arc last)
  succ : OneSucc (Mono arc last)

theorem endpoint_exists {n} {arc : Fin n → Fin n → Prop} {c : Fin n → C}
    (order : ∀ ⦃u v⦄, arc u v → u.val < v.val) (h : Local arc c) (u : Fin n) :
    ∃ t, Reach (Mono arc c) u t ∧ Sink arc t := by
  classical
  by_cases hasEdge : ∃ v, arc u v
  · obtain ⟨v, hv⟩ := hasEdge
    obtain ⟨w, hw⟩ := h.continues hv
    obtain ⟨t, p, ht⟩ := endpoint_exists order h w
    exact ⟨t, .cons hw p, ht⟩
  · exact ⟨u, .nil u, fun v hv => hasEdge ⟨v, hv⟩⟩
termination_by n - u.val
decreasing_by
  have := order hw.1
  have := w.isLt
  omega

theorem partition_of_local {n} {arc : Fin n → Fin n → Prop} {c : Fin n → C}
    (order : ∀ ⦃u v⦄, arc u v → u.val < v.val) (h : Local arc c) :
    Nonempty (LeafPathPartition arc) := by
  classical
  let last := fun v => Classical.choose (endpoint_exists order h v)
  have spec : ∀ v, Reach (Mono arc c) v (last v) ∧ Sink arc (last v) :=
    fun v => Classical.choose_spec (endpoint_exists order h v)
  have isEnd : ∀ v, Sink (Mono arc c) (last v) :=
    fun v w hw => (spec v).2 w hw.1
  have forward : ∀ ⦃u v⦄, Mono arc c u v → Mono arc last u v := by
    intro u v edge
    exact ⟨edge.1, unique_end h.succ (spec u).1 (.cons edge (spec v).1)
      (isEnd u) (isEnd v)⟩
  have backward : ∀ ⦃u v⦄, Mono arc last u v → Mono arc c u v := by
    intro u v edge
    refine ⟨edge.1, ?_⟩
    calc c u = c (last u) := (spec u).1.sameColor
         _ = c (last v) := congrArg c edge.2
         _ = c v := (spec v).1.sameColor.symm
  exact ⟨⟨last, fun v => (spec v).2, fun v => (spec v).1.mapEdges forward,
    by intro x y z a b; exact h.pred (backward a) (backward b),
    by intro x y z a b; exact h.succ (backward a) (backward b)⟩⟩

theorem local_of_partition {arc : V → V → Prop} (p : LeafPathPartition arc) :
    Local arc p.last := by
  refine ⟨p.pred, p.succ, ?_⟩
  intro u v uv
  have first : ∀ ⦃x t⦄, Reach (Mono arc p.last) x t → x ≠ t →
      ∃ w, Mono arc p.last x w := by
    intro x t path hne
    cases path with
    | nil => exact False.elim (hne rfl)
    | cons a _ => exact ⟨_, a⟩
  apply first (p.reaches u)
  intro hu
  exact (p.sink u) v (hu ▸ uv)

theorem partition_iff_local {n} {arc : Fin n → Fin n → Prop}
    (order : ∀ ⦃u v⦄, arc u v → u.val < v.val) :
    Nonempty (LeafPathPartition arc) ↔ ∃ c : Fin n → Fin n, Local arc c :=
  ⟨fun ⟨p⟩ => ⟨p.last, local_of_partition p⟩, fun ⟨_, h⟩ => partition_of_local order h⟩

end PathColors
