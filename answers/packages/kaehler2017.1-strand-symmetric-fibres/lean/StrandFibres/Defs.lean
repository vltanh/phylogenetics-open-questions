module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

/-! The DNA states A, C, G, T have indices 0, 1, 2, 3. -/

namespace StrandFibres

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

abbrev Table (ι : Type*) := ι → ι → ℝ

/-- Row linear independence, the usual nonsingularity condition for a finite square table. -/
def RowIndependent (A : Table ι) : Prop :=
  ∀ v : ι → ℝ, (∀ j, ∑ i, v i * A i j = 0) → ∀ i, v i = 0

def Stochastic (A : Table ι) : Prop :=
  (∀ i j, 0 < A i j) ∧ ∀ i, ∑ j, A i j = 1

def Probability (p : ι → ℝ) : Prop := (∀ i, 0 < p i) ∧ ∑ i, p i = 1

def SymmetricUnder (c : Equiv.Perm ι) (A : Table ι) : Prop :=
  ∀ i j, A (c i) (c j) = A i j

structure Model (ι : Type*) where
  root : ι → ℝ
  left : Table ι
  right : Table ι

def Interior (c : Equiv.Perm ι) (M : Model ι) : Prop :=
  Probability M.root ∧ Stochastic M.left ∧ Stochastic M.right ∧
    SymmetricUnder c M.left ∧ SymmetricUnder c M.right ∧
    RowIndependent M.left ∧ RowIndependent M.right

/-- Joint probability of two leaf states. -/
def observation (M : Model ι) (j k : ι) : ℝ :=
  ∑ i, M.root i * M.left i j * M.right i k

/-- Descendant emission channels act on the child states. -/
def extendedObservation {α β : Type*} (M : Model ι)
    (K : ι → α → ℝ) (L : ι → β → ℝ) (x : α) (y : β) : ℝ :=
  ∑ j, ∑ k, observation M j k * K j x * L k y

def linMix (σ : Equiv.Perm ι) (a b : ℝ) (f : ι → ℝ) (i : ι) : ℝ :=
  a * f i + b * f (σ i)

def mix (σ : Equiv.Perm ι) (t : ℝ) (f : ι → ℝ) (i : ι) : ℝ :=
  linMix σ (1 - t) t f i

def numerator (σ : Equiv.Perm ι) (t : ℝ) (f : ι → ℝ) (i : ι) : ℝ :=
  linMix σ (1 - t) (-t) f i

def unmix (σ : Equiv.Perm ι) (t : ℝ) (f : ι → ℝ) (i : ι) : ℝ :=
  numerator σ t f i / (1 - 2 * t)

def rowScale (w : ι → ℝ) (A : Table ι) : Table ι := fun i j => w i * A i j

def mixedRows (σ : Equiv.Perm ι) (a b : ℝ) (A : Table ι) : Table ι :=
  fun i j => linMix σ a b (fun r => A r j) i

/-- Cross multiplication avoids dividing by root masses in the hypothesis. -/
def RatioCompatible (c σ : Equiv.Perm ι) (p : ι → ℝ) : Prop :=
  ∀ i, p i * p (c (σ i)) = p (σ i) * p (c i)

def perturb (σ : Equiv.Perm ι) (t : ℝ) (M : Model ι) : Model ι where
  root := unmix σ t M.root
  left := fun i j => mix σ t (fun r => M.left r j) i
  right := fun i j =>
    numerator σ t (fun r => M.root r * M.right r j) i /
      numerator σ t M.root i

def InteriorBudget (M : Model ι) (m : ℝ) : Prop :=
  0 < m ∧ (∀ i, m ≤ M.root i) ∧ ∀ i j, m ≤ M.root i * M.right i j

def SmallParameter (m t : ℝ) : Prop := 0 < t ∧ t < 1 / 4 ∧ t < m / 4

/-- A common hidden-state permutation acts on the root and both sets of rows. -/
def Relabelled (M N : Model ι) : Prop :=
  ∃ ρ : Equiv.Perm ι,
    (∀ i, M.root i = N.root (ρ i)) ∧
    (∀ i j, M.left i j = N.left (ρ i) j) ∧
    (∀ i j, M.right i j = N.right (ρ i) j)

abbrev DNA := Fin 4

def complement : Equiv.Perm DNA := (Equiv.swap 0 3).trans (Equiv.swap 1 2)
def swapAT : Equiv.Perm DNA := Equiv.swap 0 3
def swapCG : Equiv.Perm DNA := Equiv.swap 1 2
def swapParallel : Equiv.Perm DNA := (Equiv.swap 0 1).trans (Equiv.swap 2 3)
def swapCrossed : Equiv.Perm DNA := (Equiv.swap 0 2).trans (Equiv.swap 1 3)

/-- Exactly the four failures in Kaehler's compositional asymmetry condition,
written polynomially; positivity makes them equivalent to the ratio statements. -/
def Collision (p : DNA → ℝ) : Prop :=
  p 0 = p 3 ∨ p 1 = p 2 ∨ p 0 * p 2 = p 1 * p 3 ∨ p 0 * p 1 = p 2 * p 3

/-- Kaehler's compositional asymmetry, apart from positivity (supplied separately). -/
def CompositionallyAsymmetric (p : DNA → ℝ) : Prop :=
  p 0 ≠ p 3 ∧ p 1 ≠ p 2 ∧ p 0 / p 3 ≠ p 1 / p 2 ∧ p 0 / p 3 ≠ p 2 / p 1

end StrandFibres
