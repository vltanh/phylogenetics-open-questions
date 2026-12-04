import Mathlib

open scoped BigOperators

namespace DepthCutsDraft

abbrev Weights (I : Type*) := I → I → ℝ

noncomputable def quadratic {I : Type*} [Fintype I]
    (A : Weights I) (x : I → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * x j

def psd {I : Type*} [Fintype I] (A : Weights I) : Prop :=
  (∀ i j, A i j = A j i) ∧ ∀ x, 0 ≤ quadratic A x

noncomputable def childCut {I : Type*} [DecidableEq I]
    (coarse fine : Weights I) : Weights I :=
  fun i j => 2 * fine i j - coarse i j +
    if i = j then coarse i i - fine i i else 0

noncomputable def matchingLayer {I : Type*} [DecidableEq I]
    (K : ℕ) (penultimate deepest : Weights I) : Weights I :=
  fun i j => if i = j then 0 else (4 : ℝ)^K * (penultimate i j - deepest i j)

noncomputable def cross {I : Type*} [Fintype I] [DecidableEq I]
    (A : Weights I) (S : Finset I) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ Sᶜ, A i j

noncomputable def inside {I : Type*} (A : Weights I) (S : Finset I) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, A i j

def occupancyCut (d m : ℕ) : ℕ :=
  (m % d) * (d - (m % d))

noncomputable def blockMatrix (split : ℕ) (left right between : ℝ) : Weights (Fin 8) :=
  fun i j => if i = j then 1 else
    if (i : ℕ) < split ∧ (j : ℕ) < split then left else
      if split ≤ (i : ℕ) ∧ split ≤ (j : ℕ) then right else between

end DepthCutsDraft
