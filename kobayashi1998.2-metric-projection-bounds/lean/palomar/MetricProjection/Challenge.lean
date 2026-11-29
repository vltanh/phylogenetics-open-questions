module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.List.TakeDrop

@[expose] public section

-- BEGIN SHARED DEFINITIONS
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

namespace MetricProjection

open scoped BigOperators

abbrev GridState (n L : ℕ) := Fin n → Fin (L + 1)
abbrev Move (n : ℕ) := Fin n → Bool

def zeroState (n L : ℕ) : GridState n L := fun _ => 0

def advance {n L : ℕ} (s : GridState n L) (m : Move n) : GridState n L :=
  fun i => if m i then ⟨min (s i + 1) L, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ else s i

def emitted {n L : ℕ} {α : Type} (S : Fin n → List α)
    (s : GridState n L) (m : Move n) : Fin n → Option α :=
  fun i => if m i then (S i)[(s i).val]? else none

def Legal {n L : ℕ} {α : Type} (S : Fin n → List α)
    (s : GridState n L) (m : Move n) : Prop :=
  ∀ i, m i = true → (s i).val < (S i).length

def Terminal {n L : ℕ} {α : Type} (S : Fin n → List α)
    (s : GridState n L) : Prop := ∀ i, (s i).val = (S i).length

/-- A lattice alignment of the supplied strings; idle all-gap columns are harmless. -/
inductive GridAlignment {n L : ℕ} {α : Type} (S : Fin n → List α) :
    GridState n L → List (Move n) → Prop
  | nil {s} : Terminal S s → GridAlignment S s []
  | cons {s m ms} : Legal S s m → GridAlignment S (advance s m) ms →
      GridAlignment S s (m :: ms)

def columns {n L : ℕ} {α : Type} (S : Fin n → List α)
    (s : GridState n L) : List (Move n) → Alignment (Fin n) α
  | [] => []
  | m :: ms => emitted S s m :: columns S (advance s m) ms

def columnCost {n L : ℕ} {α : Type} (δ : Option α → Option α → ℚ)
    (S : Fin n → List α) (s : GridState n L) (m : Move n) : ℚ :=
  ∑ i, ∑ j, if i < j then δ (emitted S s m i) (emitted S s m j) else 0

def pathCost {n L : ℕ} {α : Type} (δ : Option α → Option α → ℚ)
    (S : Fin n → List α) (s : GridState n L) : List (Move n) → ℚ
  | [] => 0
  | m :: ms => columnCost δ S s m + pathCost δ S (advance s m) ms

/-- Finite Bellman inequalities certify lower bounds without trusting the program
that produced the table. -/
def ValidPotential {n L : ℕ} {α : Type} (δ : Option α → Option α → ℚ)
    (S : Fin n → List α) (φ : GridState n L → ℚ) : Prop :=
  (∀ s, Terminal S s → φ s = 0) ∧
  ∀ s m, Legal S s m → φ s ≤ columnCost δ S s m + φ (advance s m)

def suffixRows {n L : ℕ} {α : Type} (S : Fin n → List α)
    (s : GridState n L) : Fin n → List α := fun i => (S i).drop (s i).val

def witnessSequences : Fin 5 → List Bool :=
  ![[false, true], [false, true, false], [true], [true, false, true], [true, false, false]]

def pairPatterns : Fin 10 → Fin 2 → Fin 5 :=
  ![![(canonicalIndex 0), (canonicalIndex 1)], ![(canonicalIndex 0), (canonicalIndex 2)], ![(canonicalIndex 0), (canonicalIndex 3)], ![(canonicalIndex 0), (canonicalIndex 4)], ![(canonicalIndex 1), (canonicalIndex 2)], ![(canonicalIndex 1), (canonicalIndex 3)], ![(canonicalIndex 1), (canonicalIndex 4)], ![(canonicalIndex 2), (canonicalIndex 3)], ![(canonicalIndex 2), (canonicalIndex 4)], ![(canonicalIndex 3), (canonicalIndex 4)]]

def pairValues : Fin 10 → ℚ :=
  ![1, 1, 1, 2, 2, 2, 2, 2, 2, 1]

def triplePatterns : Fin 10 → Fin 3 → Fin 5 :=
  ![![(canonicalIndex 0), (canonicalIndex 1), (canonicalIndex 2)], ![(canonicalIndex 0), (canonicalIndex 1), (canonicalIndex 3)], ![(canonicalIndex 0), (canonicalIndex 1), (canonicalIndex 4)], ![(canonicalIndex 0), (canonicalIndex 2), (canonicalIndex 3)], ![(canonicalIndex 0), (canonicalIndex 2), (canonicalIndex 4)], ![(canonicalIndex 0), (canonicalIndex 3), (canonicalIndex 4)], ![(canonicalIndex 1), (canonicalIndex 2), (canonicalIndex 3)], ![(canonicalIndex 1), (canonicalIndex 2), (canonicalIndex 4)], ![(canonicalIndex 1), (canonicalIndex 3), (canonicalIndex 4)], ![(canonicalIndex 2), (canonicalIndex 3), (canonicalIndex 4)]]

def tripleValues : Fin 10 → ℚ :=
  ![4, 4, 6, 4, 6, 4, 6, 6, 5, 5]

def witnessPath : List (Move 5) :=
  [![false, false, false, true, true],
   ![true, true, false, true, true],
   ![true, true, true, true, true],
   ![false, true, false, false, false]]

def pairVector (v : Fin 10 → ℚ) (i j : Fin 5) : ℚ :=
  ∑ p : Fin 10, if (pairPatterns p (canonicalIndex 0) = i ∧ pairPatterns p (canonicalIndex 1) = j) ∨
      (pairPatterns p (canonicalIndex 0) = j ∧ pairPatterns p (canonicalIndex 1) = i) then v p else 0

def ProjectionFeasible (v : Fin 10 → ℚ) : Prop :=
  (∀ p, pairValues p ≤ v p) ∧
  (∀ p, tripleValues p ≤
    pairVector v (triplePatterns p (canonicalIndex 0)) (triplePatterns p (canonicalIndex 1)) +
    pairVector v (triplePatterns p (canonicalIndex 0)) (triplePatterns p (canonicalIndex 2)) +
    pairVector v (triplePatterns p (canonicalIndex 1)) (triplePatterns p (canonicalIndex 2)))

def plainVector : Fin 10 → ℚ := ![1, 1, 1, 3, 2, 2, 2, 2, 2, 1]

def MetricFeasible (v : Fin 10 → ℚ) : Prop :=
  ProjectionFeasible v ∧ PairMetric (pairVector v)

def metricVector : Fin 10 → ℚ := ![1, 1, 1, 2, 2, 2, 3, 2, 3, 1]

end MetricProjection

namespace MetricProjection.HyperWitness

open scoped BigOperators

def witnessSequences : Fin 5 → List Bool :=
  ![[false, true], [true, true], [true, false], [true], [false]]

def pairPatterns : Fin 10 → Fin 2 → Fin 5 :=
  ![![(canonicalIndex 0), (canonicalIndex 1)], ![(canonicalIndex 0), (canonicalIndex 2)], ![(canonicalIndex 0), (canonicalIndex 3)], ![(canonicalIndex 0), (canonicalIndex 4)], ![(canonicalIndex 1), (canonicalIndex 2)], ![(canonicalIndex 1), (canonicalIndex 3)], ![(canonicalIndex 1), (canonicalIndex 4)], ![(canonicalIndex 2), (canonicalIndex 3)], ![(canonicalIndex 2), (canonicalIndex 4)], ![(canonicalIndex 3), (canonicalIndex 4)]]

def pairValues : Fin 10 → ℚ :=
  ![1, 2, 1, 1, 1, 1, 2, 1, 1, 1]

def triplePatterns : Fin 10 → Fin 3 → Fin 5 :=
  ![![(canonicalIndex 0), (canonicalIndex 1), (canonicalIndex 2)], ![(canonicalIndex 0), (canonicalIndex 1), (canonicalIndex 3)], ![(canonicalIndex 0), (canonicalIndex 1), (canonicalIndex 4)], ![(canonicalIndex 0), (canonicalIndex 2), (canonicalIndex 3)], ![(canonicalIndex 0), (canonicalIndex 2), (canonicalIndex 4)], ![(canonicalIndex 0), (canonicalIndex 3), (canonicalIndex 4)], ![(canonicalIndex 1), (canonicalIndex 2), (canonicalIndex 3)], ![(canonicalIndex 1), (canonicalIndex 2), (canonicalIndex 4)], ![(canonicalIndex 1), (canonicalIndex 3), (canonicalIndex 4)], ![(canonicalIndex 2), (canonicalIndex 3), (canonicalIndex 4)]]

def tripleValues : Fin 10 → ℚ :=
  ![4, 3, 4, 4, 4, 4, 3, 4, 4, 4]

def witnessPath : List (Move 5) :=
  [![true, true, true, true, true], ![true, true, true, false, false]]

def pairVector (v : Fin 10 → ℚ) (i j : Fin 5) : ℚ :=
  ∑ p : Fin 10, if (MetricProjection.HyperWitness.pairPatterns p (canonicalIndex 0) = i ∧ MetricProjection.HyperWitness.pairPatterns p (canonicalIndex 1) = j) ∨
      (MetricProjection.HyperWitness.pairPatterns p (canonicalIndex 0) = j ∧ MetricProjection.HyperWitness.pairPatterns p (canonicalIndex 1) = i) then v p else 0

def ProjectionFeasible (v : Fin 10 → ℚ) : Prop :=
  (∀ p, MetricProjection.HyperWitness.pairValues p ≤ v p) ∧
  (∀ p, MetricProjection.HyperWitness.tripleValues p ≤
    MetricProjection.HyperWitness.pairVector v (MetricProjection.HyperWitness.triplePatterns p (canonicalIndex 0)) (MetricProjection.HyperWitness.triplePatterns p (canonicalIndex 1)) +
    MetricProjection.HyperWitness.pairVector v (MetricProjection.HyperWitness.triplePatterns p (canonicalIndex 0)) (MetricProjection.HyperWitness.triplePatterns p (canonicalIndex 2)) +
    MetricProjection.HyperWitness.pairVector v (MetricProjection.HyperWitness.triplePatterns p (canonicalIndex 1)) (MetricProjection.HyperWitness.triplePatterns p (canonicalIndex 2)))

def metricVector : Fin 10 → ℚ := ![1, 2, 1, 1, 1, 1, 2, 1, 1, 2]

def hyperVector : Fin 10 → ℚ := ![1, 2, 4/3, 1, 1, 1, 2, 4/3, 1, 5/3]

def HypermetricFeasible (v : Fin 10 → ℚ) : Prop :=
  ∀ b : Fin 5 → ℤ, (∑ i, b i) = 1 →
    (∑ i, ∑ j, (b i : ℚ) * (b j : ℚ) * MetricProjection.HyperWitness.pairVector v i j) ≤ 0

end MetricProjection.HyperWitness
-- END SHARED DEFINITIONS

namespace MetricProjectionChallenge

open scoped BigOperators

open MetricProjection

variable {I J α R E V K : Type} [Fintype R] [Fintype E]

theorem pairCost_metric {δ : Option α → Option α → ℚ} (hδ : MetricScore δ)
    (A : Alignment I α) : PairMetric (pairCost δ A) := by
  sorry

theorem certificate_bound {a : R → E → ℚ} {w : E → ℚ} {weights : R → ℚ}
    (h : Certificate a w weights) {b : R → ℚ} {x : E → ℚ}
    (hx : ∀ e, 0 ≤ x e) (hb : ∀ r, b r ≤ ∑ e, a r e * x e) :
    ∑ r, weights r * b r ≤ ∑ e, w e * x e := by
  sorry

theorem certificate_consistent {a : R → E → ℚ} {w : E → ℚ} {weights : R → ℚ}
    (h : Certificate a w weights) {h₀ h₁ : R → ℚ} {c : E → ℚ}
    (hc : ∀ e, 0 ≤ c e)
    (step : ∀ r, h₀ r ≤ (∑ e, a r e * c e) + h₁ r) :
    ∑ r, weights r * h₀ r ≤ (∑ e, w e * c e) + ∑ r, weights r * h₁ r := by
  sorry

theorem maximum_consistent [DecidableEq K] (C : Finset K) (hne : C.Nonempty)
    (H₀ H₁ : K → ℚ) (cost : ℚ)
    (h : ∀ k ∈ C, H₀ k ≤ cost + H₁ k) :
    C.sup' hne H₀ ≤ cost + C.sup' hne H₁ := by
  sorry

theorem potential_bound {n L : ℕ} {α : Type} {δ : Option α → Option α → ℚ}
    {S : Fin n → List α} {φ : GridState n L → ℚ}
    (hφ : ValidPotential δ S φ) {s : GridState n L} {ms : List (Move n)}
    (hA : GridAlignment S s ms) : φ s ≤ pathCost δ S s ms := by
  sorry

theorem pair_optimal (p : Fin 10) :
    (∀ ms, GridAlignment (witnessSequences ∘ pairPatterns p) (zeroState 2 3) ms →
      pairValues p ≤ pathCost unitScore (witnessSequences ∘ pairPatterns p)
        (zeroState 2 3) ms) ∧
    ∃ ms, GridAlignment (witnessSequences ∘ pairPatterns p) (zeroState 2 3) ms ∧
      pathCost unitScore (witnessSequences ∘ pairPatterns p) (zeroState 2 3) ms =
        pairValues p := by
  sorry

theorem triple_optimal (p : Fin 10) :
    (∀ ms, GridAlignment (witnessSequences ∘ triplePatterns p) (zeroState 3 3) ms →
      tripleValues p ≤ pathCost unitScore (witnessSequences ∘ triplePatterns p)
        (zeroState 3 3) ms) ∧
    ∃ ms, GridAlignment (witnessSequences ∘ triplePatterns p) (zeroState 3 3) ms ∧
      pathCost unitScore (witnessSequences ∘ triplePatterns p) (zeroState 3 3) ms =
        tripleValues p := by
  sorry

theorem strict_witness :
    (ProjectionFeasible plainVector ∧ (∑ p, plainVector p) = 17) ∧
    (∀ v, ProjectionFeasible v → 17 ≤ ∑ p, v p) ∧
    (MetricFeasible metricVector ∧ (∑ p, metricVector p) = 18) ∧
    (∀ v, MetricFeasible v → 18 ≤ ∑ p, v p) ∧
    (∀ ms, GridAlignment witnessSequences (zeroState 5 3) ms →
      18 ≤ pathCost unitScore witnessSequences (zeroState 5 3) ms) ∧
    (GridAlignment witnessSequences (zeroState 5 3) witnessPath ∧
      pathCost unitScore witnessSequences (zeroState 5 3) witnessPath = 18) := by
  sorry

theorem unit_pairCost_hypermetric {I α : Type} [Fintype I] [Fintype α]
    [DecidableEq α] (b : I → ℤ) (hb : ∑ i, b i = 1) (A : Alignment I α) :
    (∑ i, ∑ j, (b i : ℚ) * (b j : ℚ) * pairCost unitScore A i j) ≤ 0 := by
  sorry

theorem reoptimized_admissible {n : ℕ} {α P : Type}
    {δ : Option α → Option α → ℚ} (hδ : ∀ a b, 0 ≤ δ a b)
    {C : (Fin n → Fin n → ℚ) → Prop} (hC : ColumnClosed δ C)
    (k : P → ℕ) (f : ∀ p, Fin (k p) → Fin n) (S : Fin n → List α) :
    0 ≤ reoptimizedBound δ C k f S ∧
      reoptimizedBound δ C k f S ≤ alignmentInfimum δ S := by
  sorry

theorem reoptimized_empty {n : ℕ} {α P : Type}
    {δ : Option α → Option α → ℚ} (hδ : ∀ a b, 0 ≤ δ a b)
    {C : (Fin n → Fin n → ℚ) → Prop} (hC : ColumnClosed δ C)
    (k : P → ℕ) (f : ∀ p, Fin (k p) → Fin n) :
    reoptimizedBound δ C k f (fun _ => []) = 0 := by
  sorry

theorem reoptimized_consistent {n : ℕ} {α P : Type}
    {δ : Option α → Option α → ℚ} (hδ : ∀ a b, 0 ≤ δ a b)
    {C : (Fin n → Fin n → ℚ) → Prop} (hC : ColumnClosed δ C)
    (k : P → ℕ) (f : ∀ p, Fin (k p) → Fin n)
    (c : Fin n → Option α) (S : Fin n → List α) :
    reoptimizedBound δ C k f (prependRows c S) ≤
      (pairTotal (columnVector δ c) : ℝ) + reoptimizedBound δ C k f S := by
  sorry

theorem metric_columnClosed {n : ℕ} {α : Type}
    {δ : Option α → Option α → ℚ} (hδ : MetricScore δ) :
    ColumnClosed (n := n) δ PairMetric := by
  sorry

theorem hypermetric_columnClosed {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] :
    ColumnClosed (n := n) (@unitScore α _) HypermetricPairs := by
  sorry

theorem aligns_iff_grid {n L : ℕ} {α : Type} (S : Fin n → List α)
    (hL : ∀ i, (S i).length ≤ L) (A : Alignment (Fin n) α) :
    Aligns S A ↔ ∃ ms, GridAlignment S (zeroState n L) ms ∧
      columns S (zeroState n L) ms = A := by
  sorry

theorem metric_grid_consistent {n L : ℕ} {α P : Type}
    {δ : Option α → Option α → ℚ} (hδ : MetricScore δ)
    (k : P → ℕ) (f : ∀ p, Fin (k p) → Fin n) (S : Fin n → List α)
    (hL : ∀ i, (S i).length ≤ L) (s : GridState n L) (m : Move n)
    (hm : Legal S s m) :
    reoptimizedBound δ PairMetric k f (suffixRows S s) ≤
      (columnCost δ S s m : ℝ) +
        reoptimizedBound δ PairMetric k f (suffixRows S (advance s m)) := by
  sorry

theorem hypermetric_grid_consistent {n L : ℕ} {α P : Type}
    [Fintype α] [DecidableEq α] (k : P → ℕ) (f : ∀ p, Fin (k p) → Fin n)
    (S : Fin n → List α) (hL : ∀ i, (S i).length ≤ L)
    (s : GridState n L) (m : Move n) (hm : Legal S s m) :
    reoptimizedBound unitScore HypermetricPairs k f (suffixRows S s) ≤
      (columnCost unitScore S s m : ℝ) +
        reoptimizedBound unitScore HypermetricPairs k f (suffixRows S (advance s m)) := by
  sorry

theorem column_witness_optimal :
    (∀ A, Aligns witnessSequences A → 18 ≤ spCost unitScore A) ∧
    ∃ A, Aligns witnessSequences A ∧ spCost unitScore A = 18 := by
  sorry

theorem column_hypermetric_witness_optimal :
    (∀ A, Aligns HyperWitness.witnessSequences A → 14 ≤ spCost unitScore A) ∧
    ∃ A, Aligns HyperWitness.witnessSequences A ∧ spCost unitScore A = 14 := by
  sorry

end MetricProjectionChallenge

namespace MetricProjectionChallenge.HyperWitness

open scoped BigOperators

open MetricProjection (Alignment GridAlignment GridState Move zeroState pathCost unitScore PairMetric)
open MetricProjection.HyperWitness

theorem pair_optimal (p : Fin 10) :
    (∀ ms, GridAlignment (MetricProjection.HyperWitness.witnessSequences ∘ MetricProjection.HyperWitness.pairPatterns p) (zeroState 2 2) ms →
      MetricProjection.HyperWitness.pairValues p ≤ pathCost unitScore (MetricProjection.HyperWitness.witnessSequences ∘ MetricProjection.HyperWitness.pairPatterns p)
        (zeroState 2 2) ms) ∧
    ∃ ms, GridAlignment (MetricProjection.HyperWitness.witnessSequences ∘ MetricProjection.HyperWitness.pairPatterns p) (zeroState 2 2) ms ∧
      pathCost unitScore (MetricProjection.HyperWitness.witnessSequences ∘ MetricProjection.HyperWitness.pairPatterns p) (zeroState 2 2) ms =
        MetricProjection.HyperWitness.pairValues p := by
  sorry

theorem triple_optimal (p : Fin 10) :
    (∀ ms, GridAlignment (MetricProjection.HyperWitness.witnessSequences ∘ MetricProjection.HyperWitness.triplePatterns p) (zeroState 3 2) ms →
      MetricProjection.HyperWitness.tripleValues p ≤ pathCost unitScore (MetricProjection.HyperWitness.witnessSequences ∘ MetricProjection.HyperWitness.triplePatterns p)
        (zeroState 3 2) ms) ∧
    ∃ ms, GridAlignment (MetricProjection.HyperWitness.witnessSequences ∘ MetricProjection.HyperWitness.triplePatterns p) (zeroState 3 2) ms ∧
      pathCost unitScore (MetricProjection.HyperWitness.witnessSequences ∘ MetricProjection.HyperWitness.triplePatterns p) (zeroState 3 2) ms =
        MetricProjection.HyperWitness.tripleValues p := by
  sorry

theorem five_hypermetric_certificate (x : Fin 5 → Fin 5 → ℚ)
    (h01 : 1 ≤ x 0 1) (h02 : 2 ≤ x 0 2) (h12 : 1 ≤ x 1 2)
    (h13 : 1 ≤ x 1 3) (h14 : 2 ≤ x 1 4)
    (h034 : 4 ≤ x 0 3 + x 0 4 + x 3 4)
    (h234 : 4 ≤ x 2 3 + x 2 4 + x 3 4)
    (hp : x 0 2 + x 1 3 + x 1 4 + x 3 4 ≤
      x 0 1 + x 0 3 + x 0 4 + x 1 2 + x 2 3 + x 2 4) :
    40 ≤ 3 * (x 0 1 + x 0 2 + x 0 3 + x 0 4 + x 1 2 +
      x 1 3 + x 1 4 + x 2 3 + x 2 4 + x 3 4) := by
  sorry

theorem unit_pathCost_integral {n L : ℕ} {α : Type} [DecidableEq α]
    (S : Fin n → List α) (s : GridState n L) (ms : List (Move n)) :
    ∃ N : ℕ, pathCost unitScore S s ms = (N : ℚ) := by
  sorry

theorem strict_hypermetric_witness :
    (MetricProjection.HyperWitness.ProjectionFeasible MetricProjection.HyperWitness.metricVector ∧ PairMetric (MetricProjection.HyperWitness.pairVector MetricProjection.HyperWitness.metricVector) ∧
      (∑ p, MetricProjection.HyperWitness.metricVector p) = 13) ∧
    (∀ v, MetricProjection.HyperWitness.ProjectionFeasible v → 13 ≤ ∑ p, v p) ∧
    (∀ ms, GridAlignment MetricProjection.HyperWitness.witnessSequences (zeroState 5 2) ms →
      14 ≤ pathCost unitScore MetricProjection.HyperWitness.witnessSequences (zeroState 5 2) ms) ∧
    (GridAlignment MetricProjection.HyperWitness.witnessSequences (zeroState 5 2) MetricProjection.HyperWitness.witnessPath ∧
      pathCost unitScore MetricProjection.HyperWitness.witnessSequences (zeroState 5 2) MetricProjection.HyperWitness.witnessPath = 14) := by
  sorry

theorem full_hypermetric_relaxation :
    (MetricProjection.HyperWitness.ProjectionFeasible MetricProjection.HyperWitness.hyperVector ∧ PairMetric (MetricProjection.HyperWitness.pairVector MetricProjection.HyperWitness.hyperVector) ∧
      MetricProjection.HyperWitness.HypermetricFeasible MetricProjection.HyperWitness.hyperVector ∧ (∑ p, MetricProjection.HyperWitness.hyperVector p) = 40/3) ∧
    (∀ v, MetricProjection.HyperWitness.ProjectionFeasible v → PairMetric (MetricProjection.HyperWitness.pairVector v) →
      MetricProjection.HyperWitness.HypermetricFeasible v → 40/3 ≤ ∑ p, v p) := by
  sorry

end MetricProjectionChallenge.HyperWitness
