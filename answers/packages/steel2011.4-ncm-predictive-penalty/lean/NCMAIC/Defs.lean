module

public import Mathlib

@[expose] public section

open scoped BigOperators ENNReal
open Function

noncomputable section

namespace NCMAIC

structure Tree (V Leaf : Type) where
  root : V
  parent : V → V
  root_fixed : parent root = root
  reaches_root : ∀ v, ∃ k : ℕ, (parent^[k]) v = root
  leafAt : Leaf ↪ V
  edge_separates_leaves : ∀ v ≠ root, ∃ i j : Leaf,
    (∃ k : ℕ, (parent^[k]) (leafAt i) = v) ∧
      (∀ k : ℕ, (parent^[k]) (leafAt j) ≠ v)

abbrev Pattern (Leaf : Type) (r : ℕ) := Leaf → Fin r

def transition (r : ℕ) (x : ℝ) (a b : Fin r) : ℝ :=
  (1 - x) / (r : ℝ) + (if a = b then x else 0)

def patternProbability {V Leaf : Type} [Fintype V] [DecidableEq V]
    [Fintype Leaf] (T : Tree V Leaf) (r : ℕ) (x : V → ℝ) (p : Pattern Leaf r) : ℝ := by
  classical
  exact ∑ g : (V → Fin r),
    if ∀ i : Leaf, g (T.leafAt i) = p i then
      (1 / (r : ℝ)) * ∏ v ∈ Finset.univ.erase T.root,
        transition r (x v) (g (T.parent v)) (g v)
    else 0

def LegalFidelity {V : Type} (x : V → ℝ) : Prop := ∀ v, x v ∈ Set.Icc 0 1

def LegalLength {V : Type} (lo hi : ℝ) (t : V → ℝ) : Prop :=
  ∀ v, t v ∈ Set.Icc lo hi

def fidelity {V : Type} (t : V → ℝ) : V → ℝ :=
  fun v => Real.exp (-t v)

def IsFit {α Param : Type} (law : Param → α → ℝ)
    (allowed : Param → Prop) (x : α) (fitted : Param) : Prop :=
  allowed fitted ∧ ∀ u, allowed u → law u x ≤ law fitted x

def IsProbability {α : Type} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def extendedLoss (p : ℝ) : ℝ≥0∞ :=
  if p ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log p)

def extendedRisk {α : Type} [Fintype α] (p : α → ℝ)
    (fit : α → α → ℝ) : ℝ≥0∞ :=
  ∑ x : α, ∑ y : α, ENNReal.ofReal (p x * p y) * extendedLoss (fit x y)

def affine {α : Type} (a b : α → ℝ) (theta : ℝ) (x : α) : ℝ :=
  a x + theta * b x

def affineFit {α : Type} (a b : α → ℝ) (lo hi : ℝ) (x y : α) : ℝ :=
  affine a b (if 0 < b x then hi else lo) y

def logGap {α : Type} (a b : α → ℝ) (lo hi : ℝ) (x : α) : ℝ :=
  Real.log (affine a b hi x) - Real.log (affine a b lo x)

def positiveIndicator {α : Type} (b : α → ℝ) (x : α) : ℝ :=
  if 0 < b x then 1 else 0

def slopePlus {α : Type} [Fintype α] (b : α → ℝ) : ℝ :=
  ∑ x : α, positiveIndicator b x * b x

def slopeLog {α : Type} [Fintype α] (a b : α → ℝ) (lo hi : ℝ) : ℝ :=
  ∑ x : α, b x * logGap a b lo hi x

def training {α : Type} [Fintype α] (p : α → ℝ) (q : α → α → ℝ) : ℝ :=
  ∑ x : α, p x * (-Real.log (q x x))

def replicateRisk {α : Type} [Fintype α] (p : α → ℝ) (q : α → α → ℝ) : ℝ :=
  ∑ x : α, ∑ y : α, (p x * p y) * (-Real.log (q x y))

def meanRisk {α : Type} [Fintype α] {n : ℕ} (a b : α → ℝ) (lo hi : ℝ)
    (theta : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, replicateRisk (affine a b (theta i)) (affineFit a b lo hi)) / n

def expectedAbsoluteError {α : Type} [Fintype α] {n : ℕ}
    (a b : α → ℝ) (lo hi : ℝ) (theta : Fin n → ℝ)
    (W : (Fin n → α) → ℝ) : ℝ :=
  ∑ data : (Fin n → α),
    (∏ i : Fin n, affine a b (theta i) (data i)) * |W data - meanRisk a b lo hi theta|

def pairedTraining {α : Type} (q : α → α → ℝ) (x y : α) : ℝ :=
  -(Real.log (q x x) + Real.log (q y y)) / 2

def pairedCorrection {α : Type} (q : α → α → ℝ) (x y : α) : ℝ :=
  (Real.log (q x x) + Real.log (q y y) - Real.log (q x y) - Real.log (q y x)) / 2

def logOdds (p : ℝ) : ℝ := Real.log (p / (1 - p))

def clippedLogOdds (m : ℕ) (lo hi : ℝ) (k : ℕ) : ℝ :=
  logOdds (min hi (max lo ((k : ℝ) / m)))

def binomialWeight (m k : ℕ) (p : ℝ) : ℝ :=
  (m.choose k : ℝ) * p^k * (1 - p)^(m-k)

def binomialOptimism (m : ℕ) (lo hi p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m+1),
    binomialWeight m k p * ((k : ℝ) - m*p) * clippedLogOdds m lo hi k

end NCMAIC
