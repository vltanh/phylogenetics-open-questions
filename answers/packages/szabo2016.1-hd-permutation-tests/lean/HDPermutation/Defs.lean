module

public import Mathlib

@[expose] public section

/-! Finite definitions for conditional HD-motif tests. -/

noncomputable section

open scoped Classical

namespace HDPermutation

open scoped BigOperators

inductive Letter where
  | h | d | a | gap
  deriving DecidableEq

instance : Fintype Letter where
  elems := {.h, .d, .a, .gap}
  complete := by intro a; cases a <;> decide

inductive Memory where
  | clear | pending | seen
  deriving DecidableEq

instance : Fintype Memory where
  elems := {.clear, .pending, .seen}
  complete := by intro a; cases a <;> decide

/-- `pending` records a final nongap H. `seen` is absorbing. -/
def step : Memory → Letter → Memory
  | .seen, _ => .seen
  | .pending, .d => .seen
  | _, .h => .pending
  | q, .gap => q
  | _, _ => .clear

def run : Memory → List Letter → Memory
  | q, [] => q
  | q, x :: xs => run (step q x) xs

def degap (xs : List Letter) : List Letter := xs.filter (fun x => decide (x ≠ .gap))

/-- Independent word specification: an adjacent H,D pair occurs. -/
def HasHD : List Letter → Prop
  | [] => False
  | x :: xs => (x = .h ∧ xs.head? = some .d) ∨ HasHD xs

def columnStep {R : Type*} (q : R → Memory) (c : R → Letter) : R → Memory :=
  fun r => step (q r) (c r)

def decrement {C : Type*} [DecidableEq C] (m : C → ℕ) (c : C) : C → ℕ :=
  fun d => if d = c then m d - 1 else m d

def multiplicity {L C : Type*} [DecidableEq L] [DecidableEq C]
    (typeOf : L → C) (A : Finset L) (c : C) : ℕ :=
  (A.filter (fun a => typeOf a = c)).card

/-- Exhaustive recursion on distinct column labels. `gate` fixes permitted strata.
At full fuel `A.card`, each branch consumes every input label once. -/
def labelledCount {L C Q : Type*} [DecidableEq L]
    (typeOf : L → C) (next : Q → C → Q) (gate : ℕ → C → Bool)
    (accept : Q → ℕ) : ℕ → Finset L → Q → ℕ
  | 0, _, q => accept q
  | k + 1, A, q => ∑ a ∈ A,
      if gate (k + 1) (typeOf a) then
        labelledCount typeOf next gate accept k (A.erase a) (next q (typeOf a))
      else 0

/-- Grouped recursion; the multiplicity factor counts labelled choices exactly. -/
def groupedCount {C Q : Type*} [Fintype C] [DecidableEq C]
    (next : Q → C → Q) (gate : ℕ → C → Bool) (accept : Q → ℕ) :
    ℕ → (C → ℕ) → Q → ℕ
  | 0, _, q => accept q
  | k + 1, m, q => ∑ c,
      if gate (k + 1) c then
        m c * groupedCount next gate accept k (decrement m c) (next q c)
      else 0

def upperRank {Ω B : Type*} [Fintype Ω] [LinearOrder B]
    (score : Ω → B) (x : Ω) : ℕ :=
  (Finset.univ.filter fun y => score x ≤ score y).card

def rejectionSet {Ω B : Type*} [Fintype Ω] [LinearOrder B]
    (score : Ω → B) (k : ℕ) : Finset Ω :=
  Finset.univ.filter fun x => upperRank score x ≤ k

def rejectionMass {Ω I B : Type*} [Fintype Ω] [Fintype I] [LinearOrder B]
    (weight : Ω → ℝ) (score : Ω → I → B) (k : ℕ) (i : I) : ℝ :=
  ∑ ω, if upperRank (score ω) i ≤ k then weight ω else 0

def wordLikelihood {I C S : Type*} [Fintype I]
    (stratum : I → S) (law : S → C → ℝ) (word : I → C) : ℝ :=
  ∏ i, law (stratum i) (word i)

def edgeList {V : Type*} : List V → List (V × V)
  | [] => []
  | [_] => []
  | x :: y :: xs => (x, y) :: edgeList (y :: xs)

def arcRow {V : Type*} [DecidableEq V] (e : V × V) (v : V) : Letter :=
  if v = e.1 then .h else if v = e.2 then .d else .a

def hitArcs {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (order : List V) : Finset (V × V) :=
  E.filter fun e => run .clear (order.map (arcRow e)) = .seen

def motifScore {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (order : List V) : ℕ := (hitArcs E order).card

def HamiltonianOrder {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (order : List V) : Prop :=
  ∀ e ∈ edgeList order, e ∈ E

/-- All permutations of distinct vertex labels; no observed-score restriction. -/
def tailCount (n : ℕ) (E : Finset (Fin (n + 1) × Fin (n + 1))) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Equiv.Perm (Fin (n + 1)) =>
    k ≤ motifScore E (List.ofFn p)).card

def hamiltonianCount (n : ℕ) (E : Finset (Fin (n + 1) × Fin (n + 1))) : ℕ :=
  (Finset.univ.filter fun p : Equiv.Perm (Fin (n + 1)) =>
    HamiltonianOrder E (List.ofFn p)).card

end HDPermutation
