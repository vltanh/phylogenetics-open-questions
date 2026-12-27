module
public import RandomTreeDistance.Weighted
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomTreeDistance
open Finset Filter
open scoped Classical

def pairTail (k : ℕ) (a d : ℝ) := Real.exp (-(k : ℝ) * (min 1 a)^2 * Real.exp (-2*d) / 2048)

def WeightedTree.accuracyFloor {V : Type} [Fintype V] [DecidableEq V] (T : WeightedTree V)
    (k : ℕ) (a : ℝ) := 1 - ∑ i : V, ∑ j : V, pairTail k a (T.distance i j)

def regularWindow {V : Type} [Fintype V] [DecidableEq V] (T : WeightedTree V)
    (p h C : ℝ) : Prop :=
  2 * h - C ≤ T.diameter ∧
    ∑ i : V, ∑ j : V, Real.exp (2 * p * (T.distance i j - 2*h)) ≤ C

def WeightedExperiment.treeModel (E : WeightedExperiment) (B : ℝ)
    (tree : ∀ n, 4 ≤ n → E.Model n → WeightedTree (Fin n)) : Prop :=
  (∀ n, @MeasureTheory.IsProbabilityMeasure (E.Model n) (E.measurableModel n) (E.law n)) ∧
  (∀ n, 0 < E.minLength n) ∧
  (∀ n, @Measurable (E.Model n) ℝ (E.measurableModel n) _ (E.diameter n)) ∧
  (∀ n k, @Measurable (E.Model n) ℝ (E.measurableModel n) _ (fun t => E.success n t k)) ∧
  (∀ n t k, 0 ≤ E.success n t k ∧ E.success n t k ≤ 1) ∧
  (∀ n t, n < 4 → E.diameter n t = 0) ∧
  (∀ n hn t, let T := tree n hn t
    E.diameter n t = T.diameter ∧
    (∀ S ∈ T.splits, E.minLength n ≤ T.length S ∧ T.length S ≤ B) ∧
    ∀ k : ℕ, 0 < k → T.accuracyFloor k (E.minLength n) ≤ E.success n t k ∧
      E.success n t k ≤ T.allFiniteProbability k)

def WeightedExperiment.windowLaw (E : WeightedExperiment)
    (tree : ∀ n, 4 ≤ n → E.Model n → WeightedTree (Fin n))
    (p : ℝ) (h : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ hn : 4 ≤ n,
    ∃ A : Set (E.Model n), @MeasurableSet _ (E.measurableModel n) A ∧
    1 - ε ≤ (E.law n A).toReal ∧ ∀ t ∈ A, regularWindow (tree n hn t) p (h n) C

end RandomTreeDistance
