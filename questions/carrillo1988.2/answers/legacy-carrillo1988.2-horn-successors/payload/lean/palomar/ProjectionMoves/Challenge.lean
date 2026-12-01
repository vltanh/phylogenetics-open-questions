module
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Tactic
@[expose] public section
namespace ProjectionMoves

abbrev Cell (I : Type*) := I → ℕ
abbrev Mask (I : Type*) := I → Bool

def bump {I} (x : Cell I) (m : Mask I) (i : I) : ℕ := x i + (m i).toNat

def cellOK {I} (N : Cell I) (B : I → I → ℕ → ℕ → Prop) (x : Cell I) :=
  (∀ i, x i ≤ N i) ∧ ∀ i j, B i j (x i) (x j)

/-- Each absent local pattern gives either an implication or a conflict. All
ordered pairs may be supplied; unrestricted pairs are represented by True. -/
def forces {I} (B : I → I → ℕ → ℕ → Prop) (x : Cell I) (i j : I) : Prop :=
  ¬B i j (x i+1) (x j) ∨ ¬B j i (x j) (x i+1)

def conflict {I} (B : I → I → ℕ → ℕ → Prop) (x : Cell I) (i j : I) :=
  ¬ B i j (x i+1) (x j+1)

def model {I} (ban : I → Prop) (imp clashes : I → I → Prop) (p : I → Prop) :=
  (∀ i, p i → ¬ban i) ∧ (∀ i j, p i → imp i j → p j) ∧
    ∀ i j, p i → p j → ¬clashes i j

def closure {I} (imp : I → I → Prop) (positive : I → Prop) (i : I) :=
  ∃ j, positive j ∧ Relation.ReflTransGen imp j i

def agrees {I} (pos neg m : I → Prop) := (∀ i, pos i → m i) ∧ ∀ i, neg i → ¬m i

def feasible {I} (ban : I → Prop) (imp clashes : I → I → Prop) (pos neg : I → Prop) :=
  ∃ m, model ban imp clashes m ∧ agrees pos neg m

/-- The all-zero move is removed before emitting an alignment edge. -/
def edge {I} (N : Cell I) (B : I → I → ℕ → ℕ → Prop) (x : Cell I) (m : Mask I) :=
  (∃ i, m i=true) ∧ cellOK N B (bump x m)

def nextModels {I} (N : Cell I) (B : I → I → ℕ → ℕ → Prop) (x : Cell I) (m : Mask I) :=
  (∃ i, m i=true) ∧ model (fun i => x i=N i) (forces B x) (conflict B x) (fun i => m i=true)

inductive Walk {I} (trans : Cell I → Mask I → Prop) :
    Cell I → List (Mask I) → Cell I → Prop
  | nil (x) : Walk trans x [] x
  | cons {x m xs y} : trans x m → Walk trans (bump x m) xs y → Walk trans x (m::xs) y


noncomputable def enumerate {I} [DecidableEq I] (ban : I → Prop)
    (imp clashes : I → I → Prop) : List I → Finset I → Finset I → List (Finset I) := by
  classical
  exact fun todo pos neg =>
    match todo with
    | [] => if feasible ban imp clashes (· ∈ pos) (· ∈ neg) then [pos] else []
    | i::xs => if feasible ban imp clashes (· ∈ pos) (· ∈ neg) then
        enumerate ban imp clashes xs (insert i pos) neg ++
        enumerate ban imp clashes xs pos (insert i neg) else []
termination_by todo => todo.length

def prefixSet (solutions : Finset (List Bool)) (k : ℕ) : Finset (List Bool) :=
  solutions.biUnion (fun m => (Finset.range (k+1)).image (fun n => m.take n))

end ProjectionMoves

namespace ProjectionMovesChallenge
open ProjectionMoves

theorem pair_budget {P : Type*} [Fintype P] [DecidableEq P] (cost opt : P → ℕ)
    (lower : ∀ p, opt p ≤ cost p) (U : ℕ) (upper : ∑ p,cost p ≤ U)
    (p : P) (r : ℕ) (throughCell : r ≤ cost p) :
    r + (∑ j ∈ Finset.univ.erase p,opt j) ≤ U := by
  sorry

theorem local_iff {I} (N : Cell I) (B : I → I → ℕ → ℕ → Prop) (x : Cell I) (m : Mask I)
    (current : cellOK N B x) :
    cellOK N B (bump x m) ↔
      model (fun i => x i=N i) (forces B x) (conflict B x) (fun i => m i=true) := by
  sorry

theorem edge_iff {I} (N : Cell I) (B : I → I → ℕ → ℕ → Prop) (x : Cell I) (m : Mask I)
    (h : cellOK N B x) : edge N B x m ↔ nextModels N B x m := by
  sorry

theorem path_iff {I} (N : Cell I) (B : I → I → ℕ → ℕ → Prop)
    (x : Cell I) (p : List (Mask I)) (y : Cell I) (h : cellOK N B x) :
    Walk (edge N B) x p y ↔ Walk (nextModels N B) x p y := by
  sorry

theorem prefix_iff {I} (ban : I → Prop) (imp clashes : I → I → Prop) (pos neg : I → Prop) :
    feasible ban imp clashes pos neg ↔
      (∀ i, closure imp pos i → ¬ban i ∧ ¬neg i) ∧
        ∀ i j, closure imp pos i → closure imp pos j → ¬clashes i j := by
  sorry

theorem enumerate_iff {I} [DecidableEq I] (ban : I → Prop) (imp clashes : I → I → Prop)
    (todo : List I) (pos neg m : Finset I)
    (cover : ∀ i, i ∈ todo ∨ i ∈ pos ∨ i ∈ neg) :
    m ∈ enumerate ban imp clashes todo pos neg ↔
      model ban imp clashes (· ∈ m) ∧ agrees (· ∈ pos) (· ∈ neg) (· ∈ m) := by
  sorry

theorem prefix_bound (solutions : Finset (List Bool)) (k : ℕ) :
    (prefixSet solutions k).card ≤ solutions.card*(k+1) := by
  sorry

theorem diagonal_moves {I} [Nonempty I] (L t : ℕ) (inside : t<L) (m : Mask I) :
    edge (fun _ : I => L) (fun _ _ a b => a=b) (fun _ => t) m ↔ ∀ i, m i=true := by
  sorry

end ProjectionMovesChallenge
