import Mathlib

/-! Literal binary partial-character matrices and vertex-deletion paths.
This source is a reviewed draft; it has not been compiled. -/

namespace MissingSeparators

inductive Column (n : ℕ)
  | source
  | target
  | left (i : Fin n)
  | right (i : Fin n)
  deriving DecidableEq, Fintype

inductive Row (n : ℕ)
  | start (i : Fin n)
  | middle (i : Fin n)
  | finish (i : Fin n)
  | witness (c : Column n)
  deriving DecidableEq, Fintype

abbrev Vertex (n : ℕ) := Column n × Bool

def parent {n : ℕ} : Column n → Column n
  | .source => .target
  | _ => .source

/-- Every row observes two different characters. The witness rows make both
states occur in every character, without creating new zero-state paths. -/
def matrix {n : ℕ} : Row n → Column n → Option Bool
  | .start i, c => if c = .source ∨ c = .left i then some false else none
  | .middle i, c => if c = .left i ∨ c = .right i then some false else none
  | .finish i, c => if c = .right i ∨ c = .target then some false else none
  | .witness d, c => if c = d then some true
      else if c = parent d then some false else none

noncomputable def observedColumns {n : ℕ} (r : Row n) : Finset (Column n) := by
  classical
  exact Finset.univ.filter (fun c => matrix r c ≠ none)

/-- The actual partition-intersection graph: co-observation in one row. -/
def piAdj {n : ℕ} (u v : Vertex n) : Prop :=
  u.1 ≠ v.1 ∧ ∃ r : Row n,
    matrix r u.1 = some u.2 ∧ matrix r v.1 = some v.2

def skeleton {n : ℕ} : Column n → Column n → Prop
  | .source, .left _ => True
  | .left _, .source => True
  | .left i, .right j => i = j
  | .right i, .left j => i = j
  | .right _, .target => True
  | .target, .right _ => True
  | _, _ => False

/-- A theta graph on zero-states, with one private pendant one-state per column. -/
def expandedAdj {n : ℕ} (u v : Vertex n) : Prop :=
  match u.2, v.2 with
  | false, false => skeleton u.1 v.1
  | true, false => v.1 = parent u.1
  | false, true => u.1 = parent v.1
  | true, true => False

/-- A finite walk all of whose vertices avoid the deleted set. -/
inductive Avoid {V : Type*} (R : V → V → Prop) (S : Set V) : V → V → Prop
  | here {u} : u ∉ S → Avoid R S u u
  | step {u v w} : u ∉ S → R u v → Avoid R S v w → Avoid R S u w

def MinimalSeparator {V : Type*} (R : V → V → Prop) (S : Set V) (s t : V) : Prop :=
  s ∉ S ∧ t ∉ S ∧ ¬Avoid R S s t ∧
    ∀ T : Set V, T ⊂ S → Avoid R T s t

def Legal {n : ℕ} (S : Set (Vertex n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u.1 = v.1 → u = v

def chosen {n : ℕ} (f : Fin n → Bool) : Column n → Prop
  | .left i => f i = false
  | .right i => f i = true
  | _ => False

def cut {n : ℕ} (f : Fin n → Bool) : Set (Vertex n) :=
  {v | v.2 = false ∧ chosen f v.1}

def baseSide {n : ℕ} : Column n → Bool
  | .source => false
  | .left _ => false
  | .target => true
  | .right _ => true

def side {n : ℕ} (v : Vertex n) : Bool :=
  if v.2 then baseSide (parent v.1) else baseSide v.1

noncomputable def cutFin {n : ℕ} (f : Fin n → Bool) : Finset (Vertex n) := by
  classical
  exact Finset.univ.filter (fun v => v ∈ cut f)

noncomputable def separatorFamily (n : ℕ) : Finset (Finset (Vertex n)) := by
  classical
  exact Finset.univ.image (fun f : Fin n → Bool => cutFin f)

/-- Set every missing entry to zero. -/
def completion {n : ℕ} (r : Row n) (c : Column n) : Bool :=
  (matrix r c).getD false

abbrev StarVertex (n : ℕ) := Option (Row n)

def starAdj {n : ℕ} : StarVertex n → StarVertex n → Prop
  | none, some _ => True
  | some _, none => True
  | _, _ => False

def starValue {n : ℕ} : StarVertex n → Column n → Bool
  | none, _ => false
  | some r, c => completion r c

/-- The completed data have connected state fibres on the explicit star tree. -/
def ConvexStarCompletion (n : ℕ) : Prop :=
  (∀ (r : Row n) (c : Column n) (b : Bool),
    matrix r c = some b → starValue (some r) c = b) ∧
  ∀ (c : Column n) (b : Bool) (u v : StarVertex n),
    starValue u c = b → starValue v c = b →
      Avoid starAdj {w | starValue w c ≠ b} u v

end MissingSeparators

namespace MissingSeparatorsChallenge

open MissingSeparators

variable {n : ℕ}

theorem piAdj_iff (u v : Vertex n) : piAdj u v ↔ expandedAdj u v := by
  sorry

theorem both_states_observed (c : Column n) (b : Bool) :
    ∃ r : Row n, matrix r c = some b := by
  sorry

theorem row_support_two (r : Row n) : (observedColumns r).card = 2 := by
  sorry

theorem column_card (n : ℕ) : Fintype.card (Column n) = 2 * n + 2 := by
  sorry

theorem row_card (n : ℕ) : Fintype.card (Row n) = 5 * n + 2 := by
  sorry

theorem convex_star_completion (n : ℕ) : ConvexStarCompletion n := by
  sorry

theorem separation_iff (S : Set (Vertex n))
    (hs : (Column.source, false) ∉ S) (ht : (Column.target, false) ∉ S) :
    ¬Avoid piAdj S (Column.source, false) (Column.target, false) ↔
      ∀ i : Fin n, (Column.left i, false) ∈ S ∨ (Column.right i, false) ∈ S := by
  sorry

theorem minimal_iff_choice (S : Set (Vertex n)) :
    MinimalSeparator piAdj S (Column.source, false) (Column.target, false) ↔
      ∃ f : Fin n → Bool, S = cut f := by
  sorry

theorem separator_family_card (n : ℕ) : (separatorFamily n).card = 2 ^ n := by
  sorry

theorem family_sound (S : Finset (Vertex n)) (hS : S ∈ separatorFamily n) :
    Legal (S : Set (Vertex n)) ∧
      MinimalSeparator piAdj (S : Set (Vertex n))
        (Column.source, false) (Column.target, false) := by
  sorry

theorem cutFin_card (f : Fin n → Bool) : (cutFin f).card = n := by
  sorry

theorem matrix_injective : Function.Injective (matrix (n := n)) := by
  sorry

theorem piAdj_connected (hn : 1 ≤ n) (u v : Vertex n) :
    Avoid piAdj (∅ : Set (Vertex n)) u v := by
  sorry

end MissingSeparatorsChallenge
