import Mathlib

namespace MinimumSpreadChallenge

variable {α ι : Type*}

def starts (p : α → Bool) : Bool → List α → ℕ
  | _, [] => 0
  | previous, a :: rest =>
      (if p a && !previous then 1 else 0) + starts p (p a) rest

def joins (p : α → Bool) : Bool → List α → ℕ
  | _, [] => 0
  | previous, a :: rest =>
      (if p a && previous then 1 else 0) + joins p (p a) rest

def hits (p : α → Bool) : List α → ℕ
  | [] => 0
  | a :: rest => (if p a then 1 else 0) + hits p rest

def member [DecidableEq α] (S : Finset α) (a : α) : Bool := decide (a ∈ S)

def runs [DecidableEq α] (S : Finset α) (order : List α) : ℕ :=
  starts (member S) false order

def insideEdges [DecidableEq α] (S : Finset α) (order : List α) : ℕ :=
  joins (member S) false order

def ValidOrder (order : List α) : Prop := order.Nodup ∧ ∀ a, a ∈ order

def FamilyFeasible [DecidableEq α] (F : ι → Finset α)
    (order : List α) (k : ℕ) : Prop := ∀ i, runs (F i) order ≤ k

def LargeRow [DecidableEq α] (F : ι → Finset α) := {i : ι // 2 ≤ (F i).card}

def normalizedRow [Fintype α] [DecidableEq α] (F : ι → Finset α) :
    Option (LargeRow F) → Finset α
  | none => Finset.univ
  | some i => F i.val

inductive Vertex (ι α : Type*)
  | root
  | row (i : ι) (copy : Bool)
  | gate (a : α)
  | leaf (a : α)
  deriving DecidableEq

inductive Arc [DecidableEq α] (F : ι → Finset α) : Vertex ι α → Vertex ι α → Prop
  | rootRow (i : ι) (b : Bool) : Arc F .root (.row i b)
  | rowGate (i : ι) (b : Bool) (a : α) (h : a ∈ F i) :
      Arc F (.row i b) (.gate a)
  | gateLeaf (a : α) : Arc F (.gate a) (.leaf a)

/- A literal directed path ending at a labelled leaf. -/
inductive ToLeaf [DecidableEq α] (F : ι → Finset α) : Vertex ι α → α → Prop
  | here (a : α) : ToLeaf F (.leaf a) a
  | step {u v : Vertex ι α} {a : α} : Arc F u v → ToLeaf F v a → ToLeaf F u a

inductive Walk [DecidableEq α] (F : ι → Finset α) : Vertex ι α → Vertex ι α → ℕ → Prop
  | nil (u : Vertex ι α) : Walk F u u 0
  | cons {u v w : Vertex ι α} {d : ℕ} :
      Arc F u v → Walk F v w d → Walk F u w (d + 1)

def level : Vertex ι α → ℕ
  | .root => 0
  | .row _ _ => 1
  | .gate _ => 2
  | .leaf _ => 3

def time : Vertex ι α → ℕ
  | .root => 0
  | .row _ _ => 1
  | .gate _ => 1
  | .leaf _ => 2

def Hybrid : Vertex ι α → Prop
  | .gate _ => True
  | _ => False

def clusterSpec [DecidableEq α] (F : ι → Finset α)
    (u : Vertex ι α) (a : α) : Prop :=
  match u with
  | .root => True
  | .row i _ => a ∈ F i
  | .gate x => x = a
  | .leaf x => x = a

noncomputable def descendants [Fintype α] [DecidableEq α]
    (F : ι → Finset α) (u : Vertex ι α) : Finset α := by
  classical
  exact Finset.univ.filter (ToLeaf F u)

def NetworkFeasible [Fintype α] [DecidableEq α]
    (F : ι → Finset α) (order : List α) (k : ℕ) : Prop :=
  ∀ u : Vertex ι α, runs (descendants F u) order ≤ k

def MatrixDecision [DecidableEq α] (F : ι → Finset α) (k : ℕ) : Prop :=
  ∃ order, ValidOrder order ∧ FamilyFeasible F order k

def NetworkDecision [Fintype α] [DecidableEq α]
    (F : ι → Finset α) (k : ℕ) : Prop :=
  ∃ order, ValidOrder order ∧ NetworkFeasible F order k

section Part0

variable {α ι : Type*}

theorem starts_add_joins (p : α → Bool) (previous : Bool) (order : List α) :
    starts p previous order + joins p previous order = hits p order := by
  induction order generalizing previous with
  | nil => simp [starts, joins, hits]
  | cons a rest ih =>
      have h := ih (p a)
      cases previous <;> cases hpa : p a <;>
        simp [starts, joins, hits, hpa] at h ⊢ <;> omega

theorem hits_eq_filter_length (p : α → Bool) (order : List α) :
    hits p order = (order.filter p).length := by
  induction order with
  | nil => rfl
  | cons a rest ih =>
      cases h : p a <;> simp [hits, h, ih, Nat.add_comm]

theorem hits_le_card [DecidableEq α] (S : Finset α) (order : List α)
    (hn : order.Nodup) : hits (member S) order ≤ S.card := by
  rw [hits_eq_filter_length,
    ← List.toFinset_card_of_nodup (hn.filter (member S))]
  apply Finset.card_le_card
  intro a ha
  simpa [member] using (List.mem_filter.mp (List.mem_toFinset.mp ha)).2

theorem hits_eq_card [DecidableEq α] (S : Finset α) (order : List α)
    (hv : ValidOrder order) : hits (member S) order = S.card := by
  rw [hits_eq_filter_length,
    ← List.toFinset_card_of_nodup (hv.1.filter (member S))]
  congr 1
  ext a
  simp [member, hv.2 a]

theorem runs_add_insideEdges [DecidableEq α] (S : Finset α) (order : List α) :
    runs S order + insideEdges S order = hits (member S) order := by
  exact starts_add_joins (member S) false order

theorem runs_le_card [DecidableEq α] (S : Finset α) (order : List α)
    (hn : order.Nodup) : runs S order ≤ S.card := by
  have h := runs_add_insideEdges S order
  have hc := hits_le_card S order hn
  omega

theorem starts_true (previous : Bool) (order : List α) :
    starts (fun _ : α => true) previous order =
      if order = [] then 0 else if previous then 0 else 1 := by
  induction order generalizing previous with
  | nil => simp [starts]
  | cons a rest ih =>
      cases previous <;> simp [starts, ih]

theorem runs_univ_le_one [Fintype α] [DecidableEq α] (order : List α) :
    runs (Finset.univ : Finset α) order ≤ 1 := by
  have heq : member (Finset.univ : Finset α) = fun _ => true := by
    funext a
    simp [member]
  simp only [runs, heq, starts_true]
  split <;> norm_num

theorem runs_univ_eq_one [Fintype α] [DecidableEq α] (order : List α)
    (hne : order ≠ []) : runs (Finset.univ : Finset α) order = 1 := by
  have heq : member (Finset.univ : Finset α) = fun _ => true := by
    funext a
    simp [member]
  simp [runs, heq, starts_true, hne]

theorem normalized_feasible_iff [Fintype α] [DecidableEq α]
    (F : ι → Finset α) (order : List α) (hn : order.Nodup) (k : ℕ) (hk : 1 ≤ k) :
    FamilyFeasible (normalizedRow F) order k ↔ FamilyFeasible F order k := by
  constructor
  · intro h i
    by_cases hi : 2 ≤ (F i).card
    · exact h (some ⟨i, hi⟩)
    · have hr := runs_le_card (F i) order hn
      omega
  · intro h i
    cases i with
    | none => exact le_trans (runs_univ_le_one order) hk
    | some i => exact h i.val

theorem normalized_rows_large [Fintype α] [DecidableEq α]
    (F : ι → Finset α) (hn : 2 ≤ Fintype.card α) :
    ∀ i, 2 ≤ (normalizedRow F i).card := by
  intro i
  cases i with
  | none => simpa [normalizedRow] using hn
  | some i => exact i.property

theorem normalized_rows_cover [Fintype α] [DecidableEq α]
    (F : ι → Finset α) : ∀ a, ∃ i, a ∈ normalizedRow F i := by
  intro a
  exact ⟨none, Finset.mem_univ a⟩

/- This is the linear run-start constraint used by the position-assignment IP. -/
theorem start_bit_iff (current previous : Bool) (y : ℕ) :
    y = (if current && !previous then 1 else 0) ↔
      y ≤ (if current then 1 else 0) ∧
      y + (if previous then 1 else 0) ≤ 1 ∧
      (if current then 1 else 0) ≤ y + (if previous then 1 else 0) := by
  cases current <;> cases previous <;> simp <;> omega

theorem adjacency_budget_iff [DecidableEq α] (S : Finset α)
    (order : List α) (k : ℕ) :
    runs S order ≤ k ↔ hits (member S) order ≤ k + insideEdges S order := by
  have h := runs_add_insideEdges S order
  omega

theorem full_order_adjacency_identity [DecidableEq α] (S : Finset α)
    (order : List α) (hv : ValidOrder order) :
    runs S order + insideEdges S order = S.card := by
  rw [runs_add_insideEdges, hits_eq_card S order hv]

theorem full_order_adjacency_budget_iff [DecidableEq α] (S : Finset α)
    (order : List α) (hv : ValidOrder order) (k : ℕ) :
    runs S order ≤ k ↔ S.card ≤ k + insideEdges S order := by
  rw [adjacency_budget_iff, hits_eq_card S order hv]

end Part0

section Part1

variable {α ι : Type*} [DecidableEq α]

theorem arc_raises_level (F : ι → Finset α) {u v : Vertex ι α} (h : Arc F u v) :
    level v = level u + 1 := by
  cases h <;> rfl

theorem walk_level (F : ι → Finset α) {u v : Vertex ι α} {d : ℕ}
    (h : Walk F u v d) : level v = level u + d := by
  induction h with
  | nil u => simp
  | cons ha hw ih =>
      have hlevel := arc_raises_level F ha
      omega

theorem walk_length_le_three (F : ι → Finset α) {u v : Vertex ι α} {d : ℕ}
    (h : Walk F u v d) : d ≤ 3 := by
  have hv : level v ≤ 3 := by cases v <;> simp [level]
  have heq := walk_level F h
  omega

theorem no_positive_closed_walk (F : ι → Finset α) {u : Vertex ι α} {d : ℕ}
    (h : Walk F u u d) : d = 0 := by
  have heq := walk_level F h
  omega

theorem temporal_arc (F : ι → Finset α) {u v : Vertex ι α} (h : Arc F u v) :
    (Hybrid v → time u = time v) ∧ (¬ Hybrid v → time u < time v) := by
  cases h <;> simp [Hybrid, time]

theorem stack_free (F : ι → Finset α) {u v : Vertex ι α} (h : Arc F u v) :
    ¬ (Hybrid u ∧ Hybrid v) := by
  cases h <;> simp [Hybrid]

theorem leaf_terminal (F : ι → Finset α) (a : α) (v : Vertex ι α) :
    ¬ Arc F (.leaf a) v := by
  intro h
  cases h

theorem gate_child_iff (F : ι → Finset α) (a : α) (v : Vertex ι α) :
    Arc F (.gate a) v ↔ v = .leaf a := by
  constructor
  · intro h
    cases h
    rfl
  · intro h
    subst v
    exact Arc.gateLeaf a

theorem row_parent_iff (F : ι → Finset α) (i : ι) (b : Bool) (u : Vertex ι α) :
    Arc F u (.row i b) ↔ u = .root := by
  constructor
  · intro h
    cases h
    rfl
  · intro h
    subst u
    exact Arc.rootRow i b

theorem leaf_parent_iff (F : ι → Finset α) (a : α) (u : Vertex ι α) :
    Arc F u (.leaf a) ↔ u = .gate a := by
  constructor
  · intro h
    cases h
    rfl
  · intro h
    subst u
    exact Arc.gateLeaf a

theorem row_two_children (F : ι → Finset α) (i : ι) (b : Bool)
    (hi : 2 ≤ (F i).card) :
    ∃ u v : Vertex ι α, u ≠ v ∧ Arc F (.row i b) u ∧ Arc F (.row i b) v := by
  obtain ⟨a, ha, c, hc, hac⟩ := Finset.one_lt_card.mp (show 1 < (F i).card by omega)
  refine ⟨.gate a, .gate c, ?_, Arc.rowGate i b a ha, Arc.rowGate i b c hc⟩
  intro h
  exact hac (Vertex.gate.inj h)

theorem gate_two_parents (F : ι → Finset α) (a : α)
    (cover : ∀ x, ∃ i, x ∈ F i) :
    ∃ u v : Vertex ι α, u ≠ v ∧ Arc F u (.gate a) ∧ Arc F v (.gate a) := by
  obtain ⟨i, hi⟩ := cover a
  refine ⟨.row i false, .row i true, ?_,
    Arc.rowGate i false a hi, Arc.rowGate i true a hi⟩
  simp

theorem root_two_children (F : ι → Finset α) (i : ι) :
    ∃ u v : Vertex ι α, u ≠ v ∧ Arc F .root u ∧ Arc F .root v := by
  refine ⟨.row i false, .row i true, ?_, Arc.rootRow i false, Arc.rootRow i true⟩
  simp

theorem root_has_no_parent (F : ι → Finset α) (u : Vertex ι α) :
    ¬ Arc F u .root := by
  intro h
  cases h

theorem root_reaches (F : ι → Finset α) (cover : ∀ x, ∃ i, x ∈ F i)
    (u : Vertex ι α) : ∃ d, Walk F .root u d := by
  cases u with
  | root => exact ⟨0, Walk.nil .root⟩
  | row i b => exact ⟨1, Walk.cons (Arc.rootRow i b) (Walk.nil _)⟩
  | gate a =>
      obtain ⟨i, hi⟩ := cover a
      exact ⟨2, Walk.cons (Arc.rootRow i false)
        (Walk.cons (Arc.rowGate i false a hi) (Walk.nil _))⟩
  | leaf a =>
      obtain ⟨i, hi⟩ := cover a
      exact ⟨3, Walk.cons (Arc.rootRow i false)
        (Walk.cons (Arc.rowGate i false a hi)
          (Walk.cons (Arc.gateLeaf a) (Walk.nil _)))⟩

theorem toLeaf_sound (F : ι → Finset α) {u : Vertex ι α} {a : α}
    (h : ToLeaf F u a) : clusterSpec F u a := by
  induction h with
  | here a => rfl
  | step ha hp ih =>
      cases ha with
      | rootRow i b => trivial
      | rowGate i b x hx =>
          change x = _ at ih
          subst x
          exact hx
      | gateLeaf x => exact ih

theorem toLeaf_iff (F : ι → Finset α) (cover : ∀ x, ∃ i, x ∈ F i)
    (u : Vertex ι α) (a : α) : ToLeaf F u a ↔ clusterSpec F u a := by
  constructor
  · exact toLeaf_sound F
  · intro h
    cases u with
    | root =>
        obtain ⟨i, hi⟩ := cover a
        exact ToLeaf.step (Arc.rootRow i false)
          (ToLeaf.step (Arc.rowGate i false a hi)
            (ToLeaf.step (Arc.gateLeaf a) (ToLeaf.here a)))
    | row i b =>
        exact ToLeaf.step (Arc.rowGate i b a h)
          (ToLeaf.step (Arc.gateLeaf a) (ToLeaf.here a))
    | gate x =>
        change x = a at h
        subst x
        exact ToLeaf.step (Arc.gateLeaf a) (ToLeaf.here a)
    | leaf x =>
        change x = a at h
        subst x
        exact ToLeaf.here a

theorem descendants_eq [Fintype α] (F : ι → Finset α)
    (cover : ∀ x, ∃ i, x ∈ F i) (u : Vertex ι α) :
    descendants F u = match u with
      | .root => Finset.univ
      | .row i _ => F i
      | .gate a => {a}
      | .leaf a => {a} := by
  classical
  cases u <;> ext a <;> simp [descendants, toLeaf_iff F cover, clusterSpec, eq_comm]

end Part1

section Part2

variable {α ι : Type*} [Fintype α] [DecidableEq α]

theorem network_feasible_iff (F : ι → Finset α)
    (cover : ∀ x, ∃ i, x ∈ F i)
    (order : List α) (hn : order.Nodup) (k : ℕ) (hk : 1 ≤ k) :
    NetworkFeasible F order k ↔ FamilyFeasible F order k := by
  constructor
  · intro h i
    simpa [descendants_eq F cover] using h (.row i false)
  · intro h u
    rw [descendants_eq F cover]
    cases u with
    | root => exact le_trans (runs_univ_le_one order) hk
    | row i b => exact h i
    | gate a =>
        have hb := runs_le_card ({a} : Finset α) order hn
        simpa using le_trans hb (by simpa using hk)
    | leaf a =>
        have hb := runs_le_card ({a} : Finset α) order hn
        simpa using le_trans hb (by simpa using hk)

theorem normalized_order_equivalence (F : ι → Finset α)
    (order : List α) (hn : order.Nodup) (k : ℕ) (hk : 1 ≤ k) :
    NetworkFeasible (normalizedRow F) order k ↔ FamilyFeasible F order k := by
  exact (network_feasible_iff (normalizedRow F) (normalized_rows_cover F)
    order hn k hk).trans (normalized_feasible_iff F order hn k hk)

theorem exact_decision_reduction (F : ι → Finset α) (k : ℕ) (hk : 1 ≤ k) :
    NetworkDecision (normalizedRow F) k ↔ MatrixDecision F k := by
  constructor
  · rintro ⟨order, hv, hf⟩
    exact ⟨order, hv, (normalized_order_equivalence F order hv.1 k hk).mp hf⟩
  · rintro ⟨order, hv, hf⟩
    exact ⟨order, hv, (normalized_order_equivalence F order hv.1 k hk).mpr hf⟩

theorem same_feasible_thresholds (F : ι → Finset α) :
    {k : ℕ | 1 ≤ k ∧ NetworkDecision (normalizedRow F) k} =
      {k : ℕ | 1 ≤ k ∧ MatrixDecision F k} := by
  ext k
  constructor
  · rintro ⟨hk, hn⟩
    exact ⟨hk, (exact_decision_reduction F k hk).mp hn⟩
  · rintro ⟨hk, hm⟩
    exact ⟨hk, (exact_decision_reduction F k hk).mpr hm⟩

end Part2

end MinimumSpreadChallenge
