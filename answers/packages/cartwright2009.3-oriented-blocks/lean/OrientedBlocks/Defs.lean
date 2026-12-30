module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.List
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp

set_option autoImplicit false

@[expose] public section

namespace OrientedBlocks

open scoped BigOperators

noncomputable section

abbrev Mass := ℕ → ℝ

def probabilityMass (f : Mass) : Prop :=
  (∀ k, 0 ≤ f k) ∧ Summable f ∧ (∑' k, f k) = 1

def positiveLength (f : Mass) : Prop :=
  probabilityMass f ∧ f 0 = 0

def pgf (f : Mass) (z : ℝ) : ℝ :=
  ∑' k : ℕ, f k * z ^ k

structure Parameters where
  p : Fin 2 → ℝ
  u : Fin 2 → ℝ
  deletion : Mass
  insertion : Mass

def valid (b : Parameters) : Prop :=
  (∀ i, 0 < b.p i ∧ b.p i < 1 ∧ 0 < b.u i ∧ b.u i < 1) ∧
  positiveLength b.deletion ∧ positiveLength b.insertion

def minSupport (f : Mass) (m : ℕ) : Prop :=
  0 < m ∧ 0 < f m ∧ ∀ j < m, f j = 0

def nonGeometric (f : Mass) (m : ℕ) : Prop :=
  ¬ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ z ∈ Set.Ioo (0 : ℝ) 1,
    pgf f z = (1 - ρ) * z ^ m / (1 - ρ * z ^ m)

def separated (b : Parameters) (J : ℕ) : Prop :=
  (∀ k ≤ J, b.deletion k = 0) ∧ (∀ k > J, b.insertion k = 0)

def lengthKernel (b : Parameters) (z w : ℝ) : ℝ :=
  ((1 - b.p 0) * (1 - b.p 1) +
    b.p 0 * (1 - b.p 1) * pgf b.deletion z +
    (1 - b.p 0) * b.p 1 * pgf b.deletion w +
    b.p 0 * b.p 1 * pgf b.deletion (z * w)) *
  (1 - b.u 0 + b.u 0 * pgf b.insertion z) *
  (1 - b.u 1 + b.u 1 * pgf b.insertion w)

def lengthPgf (count : Mass) (b : Parameters) (z w : ℝ) : ℝ :=
  pgf count (lengthKernel b z w)

def sameLengthPgf (count : Mass) (b c : Parameters) : Prop :=
  ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1,
    lengthPgf count b z w = lengthPgf count c z w

def crossRatio (b : Parameters) (z w : ℝ) : ℝ :=
  lengthKernel b z w * lengthKernel b 0 0 /
    (lengthKernel b z 0 * lengthKernel b 0 w)

def odds (x : ℝ) : ℝ := x / (1 - x)

def clocks (b : Parameters) (t : Fin 2 → ℝ) (δ «λ» : ℝ) : Prop :=
  ∀ i, b.p i = Real.exp (-δ * t i) ∧ b.u i = 1 - Real.exp (-«λ» * t i)

def fraction (b : Parameters) : ℝ :=
  Real.log (b.p 0) / (Real.log (b.p 0) + Real.log (b.p 1))

def bothSilent (b : Parameters) : ℝ :=
  (1 - b.p 0) * (1 - b.p 1) * (1 - b.u 0) * (1 - b.u 1)

abbrev WordPair (σ : Type) := List σ × List σ

structure Emissions (σ : Type) where
  letter : σ → ℝ
  shared : σ → σ → ℝ

def validEmissions {σ : Type} [Fintype σ] (em : Emissions σ) : Prop :=
  (∀ x, 0 < em.letter x) ∧ (∑ x, em.letter x) = 1 ∧
  (∀ x y, 0 ≤ em.shared x y) ∧
  (∀ x, (∑ y, em.shared x y) = em.letter x) ∧
  (∀ y, (∑ x, em.shared x y) = em.letter y)

def wordWeight {σ : Type} (em : Emissions σ) (xs : List σ) : ℝ :=
  (xs.map em.letter).prod

def ancestorWeight {σ : Type} (b : Parameters) (em : Emissions σ)
    (xs : WordPair σ) : ℝ :=
  if xs.1.length = 0 then
    if xs.2.length = 0 then (1 - b.p 0) * (1 - b.p 1)
    else (1 - b.p 0) * b.p 1 * b.deletion xs.2.length * wordWeight em xs.2
  else if xs.2.length = 0 then
    b.p 0 * (1 - b.p 1) * b.deletion xs.1.length * wordWeight em xs.1
  else if xs.1.length = xs.2.length then
    b.p 0 * b.p 1 * b.deletion xs.1.length * (List.zipWith em.shared xs.1 xs.2).prod
  else 0

def insertWeight {σ : Type} (b : Parameters) (em : Emissions σ)
    (branch : Fin 2) (xs : List σ) : ℝ :=
  if xs.length = 0 then 1 - b.u branch
  else b.u branch * b.insertion xs.length * wordWeight em xs

def firstInsertWeight {σ : Type} (b : Parameters) (em : Emissions σ)
    (w : WordPair σ) : ℝ :=
  if w.2.length = 0 then insertWeight b em 0 w.1 else 0

def secondInsertWeight {σ : Type} (b : Parameters) (em : Emissions σ)
    (w : WordPair σ) : ℝ :=
  if w.1.length = 0 then insertWeight b em 1 w.2 else 0

def convolve {σ : Type} (f g : WordPair σ → ℝ) (w : WordPair σ) : ℝ :=
  ∑ i ∈ Finset.range (w.1.length + 1), ∑ j ∈ Finset.range (w.2.length + 1),
    f (w.1.take i, w.2.take j) * g (w.1.drop i, w.2.drop j)

def convolvePositive {σ : Type} (f g : WordPair σ → ℝ) : WordPair σ → ℝ :=
  convolve f (fun w => if w.1.length + w.2.length = 0 then 0 else g w)

def cycleWeight {σ : Type} (b : Parameters) (em : Emissions σ) : WordPair σ → ℝ :=
  convolve (convolve (ancestorWeight b em) (firstInsertWeight b em)) (secondInsertWeight b em)

def emptyWeight {σ : Type} (w : WordPair σ) : ℝ :=
  if w.1.length + w.2.length = 0 then 1 else 0

def repeatedCycles {σ : Type} (kernel : WordPair σ → ℝ) : ℕ → WordPair σ → ℝ
  | 0 => emptyWeight
  | n + 1 => convolve (repeatedCycles kernel n) kernel

def likelihood {σ : Type} (count : Mass) (b : Parameters)
    (em : Emissions σ) (w : WordPair σ) : ℝ :=
  ∑' n : ℕ, count n * repeatedCycles (cycleWeight b em) n w

def observedPgf {σ : Type} (count : Mass) (b : Parameters) (em : Emissions σ)
    (z w : ℝ) : ℝ :=
  ∑' xy : WordPair σ, likelihood count b em xy * z ^ xy.1.length * w ^ xy.2.length

def geometricCount (q : ℝ) : Mass :=
  fun n => (1 - q) * q ^ n

def lengthAtom {σ : Type} (count : Mass) (b : Parameters) (em : Emissions σ)
    (i j : ℕ) : ℝ :=
  ∑' w : WordPair σ, if w.1.length = i ∧ w.2.length = j then likelihood count b em w else 0

def firstLetters {σ : Type} [DecidableEq σ] (count : Mass) (b : Parameters) (em : Emissions σ)
    (m : ℕ) (x y : σ) : ℝ :=
  ∑' w : WordPair σ, if w.1.length = m ∧ w.2.length = m ∧
    w.1.head? = some x ∧ w.2.head? = some y then likelihood count b em w else 0

def sharedMass (count : Mass) (b : Parameters) (m : ℕ) : ℝ :=
  b.p 0 * b.p 1 * b.deletion m * (1 - b.u 0) * (1 - b.u 1) *
    (∑' n : ℕ, count (n + 1) * ((n + 1 : ℕ) : ℝ) * bothSilent b ^ n)

def phased {σ : Type} (q : ℝ) (b : Parameters) (em : Emissions σ)
    (A B C : WordPair σ → ℝ) : Prop :=
  ∀ w,
    let Bpos := q * convolvePositive A (ancestorWeight b em) w
    let Cpos := convolvePositive B (firstInsertWeight b em) w
    let Epos := convolvePositive C (secondInsertWeight b em) w
    A w = (emptyWeight w + (1 - b.u 1) * ((1 - b.u 0) * Bpos + Cpos) + Epos) /
      (1 - q * bothSilent b) ∧
    B w = q * (1 - b.p 0) * (1 - b.p 1) * A w + Bpos ∧
    C w = (1 - b.u 0) * B w + Cpos

end
end OrientedBlocks
