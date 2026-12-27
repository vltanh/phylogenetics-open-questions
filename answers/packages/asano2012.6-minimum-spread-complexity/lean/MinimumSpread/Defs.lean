import Mathlib

/-! Definitions only. Copied verbatim into the independent Palomar Challenge. -/
namespace MinimumSpread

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

end MinimumSpread
