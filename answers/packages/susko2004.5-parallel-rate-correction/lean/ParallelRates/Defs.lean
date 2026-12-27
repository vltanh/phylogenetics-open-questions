import Mathlib

open scoped BigOperators

noncomputable section

namespace ParallelRates

def weightedAverage {Ω : Type*} [Fintype Ω] (p f : Ω → ℝ) : ℝ :=
  ∑ x, p x * f x

def blockMoment {V : Type*} [DecidableEq V] (S : Finset V)
    (μ : V → ℝ) (B : Finset (V × V)) (r : V × V → ℝ) : ℝ :=
  (∏ i ∈ S, μ i) * ∏ e ∈ B.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S), r e

def complementRatio {V : Type*} [DecidableEq V]
    (S : Finset V) (U : Finset V → ℝ) (i j : V) : ℝ :=
  U S * U ((S.erase i).erase j) / (U (S.erase i) * U (S.erase j))

def joins {V : Type*} [DecidableEq V] (i j : V) (e : V × V) : Prop :=
  (e.1 = i ∧ e.2 = j) ∨ (e.1 = j ∧ e.2 = i)

def jcDistance (x : ℝ) : ℝ := -(3/4 : ℝ) * Real.log x

end ParallelRates
