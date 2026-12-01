import SwitchingPruning.Defs

namespace SwitchingPruning

theorem Walk.trans {V : Type*} {E : V → V → Prop} {u v w : V}
    (h : Walk E u v) (k : Walk E v w) : Walk E u w := by
  revert k
  induction h with
  | nil => intro k; exact k
  | cons huv _ ih => intro k; exact .cons huv (ih k)

theorem Walk.mono {V : Type*} {E F : V → V → Prop}
    (hEF : ∀ u v, E u v → F u v) {u v : V} (h : Walk E u v) : Walk F u v := by
  induction h with
  | nil v => exact .nil v
  | cons huv _ ih => exact .cons (hEF _ _ huv) ih

theorem Walk.last {V : Type*} {E : V → V → Prop} {u v : V}
    (h : Walk E u v) : u ≠ v → ∃ w, Walk E u w ∧ E w v := by
  induction h with
  | nil => intro h; exact False.elim (h rfl)
  | @cons u v w huv hvw ih =>
    intro huw
    by_cases hv : v = w
    · subst w
      exact ⟨u, .nil u, huv⟩
    · obtain ⟨z, hvz, hzw⟩ := ih hv
      exact ⟨z, .cons huv hvz, hzw⟩

theorem Walk.avoid {V : Type*} {E F : V → V → Prop} (S : Set V)
    (hEF : ∀ u v, E u v → F u v) {u v : V} (h : Walk E u v) :
    (∀ z ∈ S, ¬Walk E z v) → Walk (AvoidArc F S) u v := by
  induction h with
  | nil v => intro _; exact .nil v
  | @cons u v w huv hvw ih =>
    intro hfree
    exact .cons ⟨hEF u v huv,
      fun hu => hfree u hu (.cons huv hvw),
      fun hv => hfree v hv hvw⟩ (ih hfree)

theorem switching_arc_subgraph {V : Type*} {N : RankedNetwork V}
    (p : Switching N) {u v : V} (h : p.arc u v) : N.arc u v := by
  rw [← h.2]
  exact p.valid v h.1

/-- Every switching is root-connected BEFORE pruning; arbitrary choices outside
the reachable set cannot create a second root or a cycle. -/
theorem switching_root_walk {V : Type*} {N : RankedNetwork V}
    (p : Switching N) (v : V) : Walk p.arc N.root v := by
  have h : ∀ k, ∀ v : V, N.rank v = k → Walk p.arc N.root v := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hv
      by_cases hr : v = N.root
      · subst v
        exact .nil N.root
      · have hp : N.rank (p.parent v) < k := by
          have := N.increases (p.parent v) v (p.valid v hr)
          omega
        exact (ih (N.rank (p.parent v)) hp (p.parent v) rfl).trans
          (.cons ⟨hr, rfl⟩ (.nil v))
  exact h (N.rank v) v rfl

theorem reachable_predecessor {V : Type*} {N : RankedNetwork V} {S : Set V}
    {v : V} (h : ReachAvoid N S v) (hv : v ≠ N.root) :
    ∃ u, N.arc u v ∧ ReachAvoid N S u := by
  obtain ⟨u, hpath, huv⟩ := h.2.last hv.symm
  exact ⟨u, huv.1, huv.2.1, hpath⟩

/-- A literal predecessor construction, with no reachability oracle assumption. -/
theorem reachable_implies_prunable {V : Type*} (N : RankedNetwork V)
    (L S : Set V) (h : LeavesReachable N L S) :
    ∃ p : Switching N, Prunes p.arc L S := by
  classical
  have good : ∀ v, v ≠ N.root → ReachAvoid N S v →
      ∃ u, N.arc u v ∧ ReachAvoid N S u := by
    intro v hv hr
    exact reachable_predecessor hr hv
  let par : V → V := fun v =>
    if hv : v = N.root then N.root
    else if hr : ReachAvoid N S v then (good v hv hr).choose
    else (N.parent_exists v hv).choose
  have valid : ∀ v, v ≠ N.root → N.arc (par v) v := by
    intro v hv
    by_cases hr : ReachAvoid N S v
    · simpa only [par, dif_neg hv, dif_pos hr] using (good v hv hr).choose_spec.1
    · simpa only [par, dif_neg hv, dif_neg hr] using (N.parent_exists v hv).choose_spec
  have keeps : ∀ v, v ≠ N.root → ReachAvoid N S v → ReachAvoid N S (par v) := by
    intro v hv hr
    simpa only [par, dif_neg hv, dif_pos hr] using (good v hv hr).choose_spec.2
  let p : Switching N := ⟨par, valid⟩
  have backwards : ∀ u v, Walk p.arc u v → ReachAvoid N S v → ReachAvoid N S u := by
    intro u v hp
    induction hp with
    | nil => exact id
    | @cons u v w huv hvw ih =>
      intro hw
      have hv := ih hw
      have hpv := keeps v huv.1 hv
      have he : par v = u := huv.2
      simpa only [he] using hpv
  refine ⟨p, ?_⟩
  intro v hv hlive
  obtain ⟨l, hl, hvl⟩ := hlive
  exact (backwards v l hvl (h.2 l hl)).1 hv

theorem prunable_implies_reachable {V : Type*} (N : RankedNetwork V)
    (L S : Set V) (hL : L.Nonempty) (p : Switching N) (h : Prunes p.arc L S) :
    LeavesReachable N L S := by
  obtain ⟨l₀, hl₀⟩ := hL
  refine ⟨?_, ?_⟩
  · intro hr
    exact h N.root hr ⟨l₀, hl₀, switching_root_walk p l₀⟩
  · intro l hl
    have hfree : ∀ z ∈ S, ¬Walk p.arc z l := by
      intro z hz hp
      exact h z hz ⟨l, hl, hp⟩
    exact ⟨fun hs => hfree l hs (.nil l),
      (switching_root_walk p l).avoid S (fun _ _ he => switching_arc_subgraph p he) hfree⟩

/-- Simultaneous pruning of ANY prescribed set is a reachability question. -/
theorem simultaneous_pruning_iff {V : Type*} (N : RankedNetwork V)
    (L S : Set V) (hL : L.Nonempty) :
    (∃ p : Switching N, Prunes p.arc L S) ↔ LeavesReachable N L S := by
  constructor
  · rintro ⟨p, hp⟩
    exact prunable_implies_reachable N L S hL p hp
  · exact reachable_implies_prunable N L S

/-- The familiar visibility/dominator condition is the singleton specialization. -/
theorem unavoidable_vertex_iff {V : Type*} (N : RankedNetwork V)
    (L : Set V) (hL : L.Nonempty) (v : V) :
    (∀ p : Switching N, Live p.arc L v) ↔ ¬LeavesReachable N L {v} := by
  classical
  have h := simultaneous_pruning_iff N L {v} hL
  simp only [Prunes, Set.mem_singleton_iff, forall_eq] at h
  constructor
  · intro hall hr
    obtain ⟨p, hn⟩ := h.mpr hr
    exact hn (hall p)
  · intro hn p
    by_contra hv
    exact hn (h.mp ⟨p, hv⟩)

end SwitchingPruning
