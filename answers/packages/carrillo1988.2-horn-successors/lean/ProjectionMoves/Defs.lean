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
