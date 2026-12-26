module

public import MetricProjection.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

namespace MetricProjection

open scoped BigOperators

/-- Prepend the symbols emitted by one column, leaving gap rows unchanged. -/
def prependRows {I α : Type} (c : I → Option α) (S : I → List α) : I → List α :=
  fun i => match c i with
    | none => S i
    | some a => a :: S i

/-- A concrete alignment exists for every finite family: emit each row in turn. -/
def serialAlignment {α : Type} : {n : ℕ} → (Fin n → List α) → Alignment (Fin n) α
  | 0, _ => []
  | n + 1, S =>
      (S (canonicalIndex 0)).map (fun a => Fin.cases (some a) (fun _ => none)) ++
      (serialAlignment (fun i : Fin n => S i.succ)).map (fun c => Fin.cases none c)

/-- Exact alignment costs, embedded in the reals to take genuine infima. -/
def alignmentValues {n : ℕ} {α : Type} (δ : Option α → Option α → ℚ)
    (S : Fin n → List α) : Set ℝ :=
  {r | ∃ A, Aligns S A ∧ r = (spCost δ A : ℝ)}

/-- Exact suffix alignment value, with arbitrary input lengths. -/
noncomputable def alignmentInfimum {n : ℕ} {α : Type}
    (δ : Option α → Option α → ℚ) (S : Fin n → List α) : ℝ :=
  sInf (alignmentValues δ S)

/-- Sum an arbitrary rational pair vector once per unordered pair. -/
def pairTotal {n : ℕ} (x : Fin n → Fin n → ℚ) : ℚ :=
  ∑ i, ∑ j, if i < j then x i j else 0

/-- The objective of a projected pair vector. Patterns may have any size. -/
def projectedTotal {n k : ℕ} (f : Fin k → Fin n) (x : Fin n → Fin n → ℚ) : ℚ :=
  ∑ i, ∑ j, if i < j then x (f i) (f j) else 0

/-- The pair vector consumed by a single alignment column. -/
def columnVector {n : ℕ} {α : Type} (δ : Option α → Option α → ℚ)
    (c : Fin n → Option α) : Fin n → Fin n → ℚ := fun i j => δ (c i) (c j)

/-- Compatibility conditions that hold for columns and are closed under addition.
No finite generation, polyhedrality, or existence of a minimizer is assumed. -/
structure ColumnClosed {n : ℕ} {α : Type} (δ : Option α → Option α → ℚ)
    (C : (Fin n → Fin n → ℚ) → Prop) : Prop where
  zero : C (fun _ _ => 0)
  add : ∀ x y, C x → C y → C (fun i j => x i j + y i j)
  column : ∀ c, C (columnVector δ c)
  nonneg : ∀ x, C x → ∀ i j, 0 ≤ x i j

/-- Metric compatibility together with every integer hypermetric inequality. -/
def HypermetricPairs {n : ℕ} (x : Fin n → Fin n → ℚ) : Prop :=
  PairMetric x ∧ ∀ b : Fin n → ℤ, (∑ i, b i) = 1 →
    (∑ i, ∑ j, (b i : ℚ) * (b j : ℚ) * x i j) ≤ 0

/-- The unrestricted primal relaxation for a fixed family of exact projections.
The full rational pair vector is reoptimized at every suffix state. -/
def FullProjectionFeasible {n : ℕ} {α P : Type}
    (δ : Option α → Option α → ℚ) (C : (Fin n → Fin n → ℚ) → Prop)
    (k : P → ℕ) (f : ∀ p, Fin (k p) → Fin n) (S : Fin n → List α)
    (x : Fin n → Fin n → ℚ) : Prop :=
  C x ∧ ∀ p, alignmentInfimum δ (S ∘ f p) ≤ (projectedTotal (f p) x : ℝ)

def relaxationValues {n : ℕ} {α P : Type}
    (δ : Option α → Option α → ℚ) (C : (Fin n → Fin n → ℚ) → Prop)
    (k : P → ℕ) (f : ∀ p, Fin (k p) → Fin n) (S : Fin n → List α) : Set ℝ :=
  {r | ∃ x, FullProjectionFeasible δ C k f S x ∧ r = (pairTotal x : ℝ)}

/-- The full relaxation value, not a maximum over a selected certificate pool. -/
noncomputable def reoptimizedBound {n : ℕ} {α P : Type}
    (δ : Option α → Option α → ℚ) (C : (Fin n → Fin n → ℚ) → Prop)
    (k : P → ℕ) (f : ∀ p, Fin (k p) → Fin n) (S : Fin n → List α) : ℝ :=
  sInf (relaxationValues δ C k f S)

end MetricProjection
