module

public import Mathlib

/-!
Canonical definitions for ordered column words and erasure of invisible columns.
`none` is the invisible all-gap column; `some a` is a visible column.
There are no stochastic-process or correctness assumptions in these definitions.
-/
@[expose] public noncomputable section
open scoped BigOperators Classical

namespace ColumnNormalization

def wordWeight {α : Type*} (w : α → ℝ) (xs : List α) : ℝ :=
  (xs.map w).prod

def wordLaw {α : Type*} (C : ℝ) (w : α → ℝ) (xs : List α) : ℝ :=
  C * wordWeight w xs

def columnMass {α : Type*} [Fintype α] (w : α → ℝ) : ℝ := ∑ a, w a

def augmentedWeight {α : Type*} (g : ℝ) (v : α → ℝ) : Option α → ℝ
  | none => g
  | some a => v a

def eraseHidden {α : Type*} (xs : List (Option α)) : List α :=
  xs.filterMap id

/-- Exactly one natural-number gap run before every visible column and after the last. -/
def GapRuns {α : Type*} : List α → Type
  | [] => ℕ
  | _ :: xs => ℕ × GapRuns xs

def inflate {α : Type*} : (xs : List α) → GapRuns xs → List (Option α)
  | [], n => List.replicate n none
  | a :: xs, (n, r) => List.replicate n none ++ some a :: inflate xs r

def addHidden {α : Type*} : (xs : List α) → GapRuns xs → GapRuns xs
  | [], n => (show ℕ from n) + 1
  | _ :: _, (n, r) => (n + 1, r)

def runWeight {α : Type*} (g : ℝ) : (xs : List α) → GapRuns xs → ℝ
  | [], n => g ^ (show ℕ from n)
  | _ :: xs, (n, r) => g ^ n * runWeight g xs r

/-- The actual erasure fibre, including all positions of all invisible columns. -/
def ErasureFiber {α : Type*} (xs : List α) :=
  {h : List (Option α) // eraseHidden h = xs}

def erasedMass {α : Type*} (C g : ℝ) (v : α → ℝ) (xs : List α) : ℝ :=
  ∑' h : ErasureFiber xs, wordLaw C (augmentedWeight g v) h.val

/-- Literal single-denominator expression in Rivas--Eddy (2008), equation (29). -/
def singleFactorMass {α : Type*} (C g : ℝ) (v : α → ℝ) (xs : List α) : ℝ :=
  C / (1 - g) * wordWeight v xs

/-- Positive damping works for every finite nonnegative column-weight vector. -/
def canonicalActivity (T : ℝ) : ℝ := 1 / (1 + T)

/-- Three possible visible homology columns for a unary alphabet on two leaves. -/
inductive DeletionColumn
  | leftOnly | rightOnly | both
  deriving DecidableEq

instance : Fintype DeletionColumn :=
  Fintype.ofList [.leftOnly, .rightOnly, .both] (by
    intro column
    cases column <;> simp)

def deletionPattern : Bool × Bool → Option DeletionColumn
  | (false, false) => none
  | (true, false) => some .leftOnly
  | (false, true) => some .rightOnly
  | (true, true) => some .both

def survivalWeight (d : ℝ) : Bool → ℝ
  | false => d
  | true => 1 - d

def deletionSite (d₁ d₂ : ℝ) : Option DeletionColumn → ℝ
  | none => d₁ * d₂
  | some .leftOnly => (1 - d₁) * d₂
  | some .rightOnly => d₁ * (1 - d₂)
  | some .both => (1 - d₁) * (1 - d₂)

def shortDeletionHistories : Finset (List (Option DeletionColumn)) :=
  { [some .both], [none, some .both], [some .both, none],
    [none, none, some .both], [none, some .both, none], [some .both, none, none] }

def residueObservation {α : Type*} (d : ℝ) (P : α → α → ℝ) (i : α) : Option α → ℝ
  | none => d
  | some j => (1 - d) * P i j

def labelledDeletionSite {α : Type*} [Fintype α] (pi : α → ℝ)
    (d₁ d₂ : ℝ) (P₁ P₂ : α → α → ℝ) (u : Option α × Option α) : ℝ :=
  ∑ i, pi i * (residueObservation d₁ P₁ i u.1 * residueObservation d₂ P₂ i u.2)

def deletionMask {α : Type*} (u : Option α × Option α) : Bool × Bool :=
  (u.1.isSome, u.2.isSome)

def labelledMaskWeight {α : Type*} [Fintype α] (pi : α → ℝ)
    (d₁ d₂ : ℝ) (P₁ P₂ : α → α → ℝ) (m : Bool × Bool) : ℝ :=
  ∑ u : Option α × Option α,
    if deletionMask u = m then labelledDeletionSite pi d₁ d₂ P₁ P₂ u else 0

end ColumnNormalization
