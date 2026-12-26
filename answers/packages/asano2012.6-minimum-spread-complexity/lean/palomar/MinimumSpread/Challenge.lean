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
  sorry

theorem hits_eq_filter_length (p : α → Bool) (order : List α) :
    hits p order = (order.filter p).length := by
  sorry

theorem hits_le_card [DecidableEq α] (S : Finset α) (order : List α)
    (hn : order.Nodup) : hits (member S) order ≤ S.card := by
  sorry

theorem hits_eq_card [DecidableEq α] (S : Finset α) (order : List α)
    (hv : ValidOrder order) : hits (member S) order = S.card := by
  sorry

theorem runs_add_insideEdges [DecidableEq α] (S : Finset α) (order : List α) :
    runs S order + insideEdges S order = hits (member S) order := by
  sorry

theorem runs_le_card [DecidableEq α] (S : Finset α) (order : List α)
    (hn : order.Nodup) : runs S order ≤ S.card := by
  sorry

theorem starts_true (previous : Bool) (order : List α) :
    starts (fun _ : α => true) previous order =
      if order = [] then 0 else if previous then 0 else 1 := by
  sorry

theorem runs_univ_le_one [Fintype α] [DecidableEq α] (order : List α) :
    runs (Finset.univ : Finset α) order ≤ 1 := by
  sorry

theorem runs_univ_eq_one [Fintype α] [DecidableEq α] (order : List α)
    (hne : order ≠ []) : runs (Finset.univ : Finset α) order = 1 := by
  sorry

theorem normalized_feasible_iff [Fintype α] [DecidableEq α]
    (F : ι → Finset α) (order : List α) (hn : order.Nodup) (k : ℕ) (hk : 1 ≤ k) :
    FamilyFeasible (normalizedRow F) order k ↔ FamilyFeasible F order k := by
  sorry

theorem normalized_rows_large [Fintype α] [DecidableEq α]
    (F : ι → Finset α) (hn : 2 ≤ Fintype.card α) :
    ∀ i, 2 ≤ (normalizedRow F i).card := by
  sorry

theorem normalized_rows_cover [Fintype α] [DecidableEq α]
    (F : ι → Finset α) : ∀ a, ∃ i, a ∈ normalizedRow F i := by
  sorry

theorem start_bit_iff (current previous : Bool) (y : ℕ) :
    y = (if current && !previous then 1 else 0) ↔
      y ≤ (if current then 1 else 0) ∧
      y + (if previous then 1 else 0) ≤ 1 ∧
      (if current then 1 else 0) ≤ y + (if previous then 1 else 0) := by
  sorry

theorem adjacency_budget_iff [DecidableEq α] (S : Finset α)
    (order : List α) (k : ℕ) :
    runs S order ≤ k ↔ hits (member S) order ≤ k + insideEdges S order := by
  sorry

theorem full_order_adjacency_identity [DecidableEq α] (S : Finset α)
    (order : List α) (hv : ValidOrder order) :
    runs S order + insideEdges S order = S.card := by
  sorry

theorem full_order_adjacency_budget_iff [DecidableEq α] (S : Finset α)
    (order : List α) (hv : ValidOrder order) (k : ℕ) :
    runs S order ≤ k ↔ S.card ≤ k + insideEdges S order := by
  sorry

end Part0

section Part1

variable {α ι : Type*} [DecidableEq α]

theorem arc_raises_level (F : ι → Finset α) {u v : Vertex ι α} (h : Arc F u v) :
    level v = level u + 1 := by
  sorry

theorem walk_level (F : ι → Finset α) {u v : Vertex ι α} {d : ℕ}
    (h : Walk F u v d) : level v = level u + d := by
  sorry

theorem walk_length_le_three (F : ι → Finset α) {u v : Vertex ι α} {d : ℕ}
    (h : Walk F u v d) : d ≤ 3 := by
  sorry

theorem no_positive_closed_walk (F : ι → Finset α) {u : Vertex ι α} {d : ℕ}
    (h : Walk F u u d) : d = 0 := by
  sorry

theorem temporal_arc (F : ι → Finset α) {u v : Vertex ι α} (h : Arc F u v) :
    (Hybrid v → time u = time v) ∧ (¬ Hybrid v → time u < time v) := by
  sorry

theorem stack_free (F : ι → Finset α) {u v : Vertex ι α} (h : Arc F u v) :
    ¬ (Hybrid u ∧ Hybrid v) := by
  sorry

theorem leaf_terminal (F : ι → Finset α) (a : α) (v : Vertex ι α) :
    ¬ Arc F (.leaf a) v := by
  sorry

theorem gate_child_iff (F : ι → Finset α) (a : α) (v : Vertex ι α) :
    Arc F (.gate a) v ↔ v = .leaf a := by
  sorry

theorem row_parent_iff (F : ι → Finset α) (i : ι) (b : Bool) (u : Vertex ι α) :
    Arc F u (.row i b) ↔ u = .root := by
  sorry

theorem leaf_parent_iff (F : ι → Finset α) (a : α) (u : Vertex ι α) :
    Arc F u (.leaf a) ↔ u = .gate a := by
  sorry

theorem row_two_children (F : ι → Finset α) (i : ι) (b : Bool)
    (hi : 2 ≤ (F i).card) :
    ∃ u v : Vertex ι α, u ≠ v ∧ Arc F (.row i b) u ∧ Arc F (.row i b) v := by
  sorry

theorem gate_two_parents (F : ι → Finset α) (a : α)
    (cover : ∀ x, ∃ i, x ∈ F i) :
    ∃ u v : Vertex ι α, u ≠ v ∧ Arc F u (.gate a) ∧ Arc F v (.gate a) := by
  sorry

theorem root_two_children (F : ι → Finset α) (i : ι) :
    ∃ u v : Vertex ι α, u ≠ v ∧ Arc F .root u ∧ Arc F .root v := by
  sorry

theorem root_has_no_parent (F : ι → Finset α) (u : Vertex ι α) :
    ¬ Arc F u .root := by
  sorry

theorem root_reaches (F : ι → Finset α) (cover : ∀ x, ∃ i, x ∈ F i)
    (u : Vertex ι α) : ∃ d, Walk F .root u d := by
  sorry

theorem toLeaf_sound (F : ι → Finset α) {u : Vertex ι α} {a : α}
    (h : ToLeaf F u a) : clusterSpec F u a := by
  sorry

theorem toLeaf_iff (F : ι → Finset α) (cover : ∀ x, ∃ i, x ∈ F i)
    (u : Vertex ι α) (a : α) : ToLeaf F u a ↔ clusterSpec F u a := by
  sorry

theorem descendants_eq [Fintype α] (F : ι → Finset α)
    (cover : ∀ x, ∃ i, x ∈ F i) (u : Vertex ι α) :
    descendants F u = match u with
      | .root => Finset.univ
      | .row i _ => F i
      | .gate a => {a}
      | .leaf a => {a} := by
  sorry

end Part1

section Part2

variable {α ι : Type*} [Fintype α] [DecidableEq α]

theorem network_feasible_iff (F : ι → Finset α)
    (cover : ∀ x, ∃ i, x ∈ F i)
    (order : List α) (hn : order.Nodup) (k : ℕ) (hk : 1 ≤ k) :
    NetworkFeasible F order k ↔ FamilyFeasible F order k := by
  sorry

theorem normalized_order_equivalence (F : ι → Finset α)
    (order : List α) (hn : order.Nodup) (k : ℕ) (hk : 1 ≤ k) :
    NetworkFeasible (normalizedRow F) order k ↔ FamilyFeasible F order k := by
  sorry

theorem exact_decision_reduction (F : ι → Finset α) (k : ℕ) (hk : 1 ≤ k) :
    NetworkDecision (normalizedRow F) k ↔ MatrixDecision F k := by
  sorry

theorem same_feasible_thresholds (F : ι → Finset α) :
    {k : ℕ | 1 ≤ k ∧ NetworkDecision (normalizedRow F) k} =
      {k : ℕ | 1 ≤ k ∧ MatrixDecision F k} := by
  sorry

end Part2

end MinimumSpreadChallenge
