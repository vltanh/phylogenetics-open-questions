module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

namespace MetricProjection

open scoped BigOperators

/-- A canonical finite index with an explicit bound proof. This avoids fresh
module-local `NeZero` proofs when independently copying finite model definitions. -/
abbrev canonicalIndex {n : ℕ} (k : ℕ) : Fin (n + 1) :=
  ⟨k % (n + 1), Nat.mod_lt k (Nat.succ_pos n)⟩

/-- An alignment is a finite list of columns; `none` is a gap. All-gap columns
are allowed and cost zero under the scoring assumptions below. -/
abbrev Alignment (I α : Type) := List (I → Option α)

/-- The unaligned input row obtained by removing gaps. -/
def row {I α : Type} (A : Alignment I α) (i : I) : List α :=
  A.filterMap (fun c => c i)

/-- An alignment of the specified, arbitrary finite input strings. -/
def Aligns {I α : Type} (S : I → List α) (A : Alignment I α) : Prop :=
  ∀ i, row A i = S i

/-- Restriction of columns to a selected collection of sequences. -/
def project {I J α : Type} (f : J → I) (A : Alignment I α) : Alignment J α :=
  A.map (fun c j => c (f j))

/-- The cost of the induced pairwise alignment, retaining harmless double gaps. -/
def pairCost {I α : Type} (δ : Option α → Option α → ℚ)
    (A : Alignment I α) (i j : I) : ℚ :=
  (A.map (fun c => δ (c i) (c j))).sum

/-- The usual sum of pairs, counting each unordered pair once. -/
def spCost {I α : Type} [Fintype I] [LinearOrder I]
    (δ : Option α → Option α → ℚ) (A : Alignment I α) : ℚ :=
  ∑ i, ∑ j, if i < j then pairCost δ A i j else 0

/-- Required properties of the score on the alphabet with its gap symbol. -/
structure MetricScore {α : Type} (δ : Option α → Option α → ℚ) : Prop where
  nonneg : ∀ a b, 0 ≤ δ a b
  self : ∀ a, δ a a = 0
  symm : ∀ a b, δ a b = δ b a
  triangle : ∀ a b c, δ a c ≤ δ a b + δ b c

/-- Standard 0/1 mismatch and linear gap cost. -/
def unitScore {α : Type} [DecidableEq α] (a b : Option α) : ℚ :=
  if a = b then 0 else 1

/-- A nonnegative pair vector is compatible with column metric constraints. -/
structure PairMetric {I : Type} (x : I → I → ℚ) : Prop where
  nonneg : ∀ i j, 0 ≤ x i j
  self : ∀ i, x i i = 0
  symm : ∀ i j, x i j = x j i
  triangle : ∀ i j k, x i k ≤ x i j + x j k

/-- A general finite rational lower-bound certificate. Rows can include projected
alignment bounds and zero-right-hand-side metric inequalities. -/
structure Certificate {R E : Type} [Fintype R] (a : R → E → ℚ)
    (objective : E → ℚ) (weights : R → ℚ) : Prop where
  nonneg : ∀ r, 0 ≤ weights r
  capacity : ∀ e, ∑ r, weights r * a r e ≤ objective e

/-- A pattern family need not contain every pair or every fixed-size subset. -/
def patternCost {I α : Type} [Fintype I] [LinearOrder I]
    (δ : Option α → Option α → ℚ) (A : Alignment I α) (P : Finset I) : ℚ :=
  ∑ i ∈ P, ∑ j ∈ P, if i < j then pairCost δ A i j else 0

end MetricProjection
