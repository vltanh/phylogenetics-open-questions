import Mathlib

open scoped BigOperators

noncomputable section

namespace ParametricKimura

abbrev Summary (d : ℕ) := Fin d → ℝ

def value {d : ℕ} (c x : Summary d) : ℝ := ∑ i, c i * x i

def lexBefore {d : ℕ} (x y : Summary d) : Prop :=
  ∃ i, x i < y i ∧ ∀ j, j < i → x j = y j

def selects {d : ℕ} (s : Set (Summary d)) (c x : Summary d) : Prop :=
  x ∈ s ∧ ∀ y ∈ s, value c y ≤ value c x ∧
      (lexBefore y x → value c y < value c x)

def exposed {d : ℕ} (s : Set (Summary d)) (x : Summary d) : Prop :=
  x ∈ s ∧ ∃ c, ∀ y ∈ s, y ≠ x → value c y < value c x

def tupleSum {I : Type*} [Fintype I] {d : ℕ} (u : I → Summary d) : Summary d :=
  fun j => ∑ i, u i j

def sumSet {I : Type*} [Fintype I] {d : ℕ} (s : I → Set (Summary d)) :
    Set (Summary d) :=
  {v | ∃ u : I → Summary d, (∀ i, u i ∈ s i) ∧ tupleSum u = v}

def corrected80 (p q r : ℝ) : ℝ :=
  -1/2 * Real.log (1 - 2*q - p - r) - 1/4 * Real.log (1 - 2*(p+r))

def corrected81 (p q r : ℝ) : ℝ :=
  -1/4 * (Real.log (1-2*(p+q)) + Real.log (1-2*(p+r)) + Real.log (1-2*(q+r)))

def truncatedLog (x : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, 2 * (((x-1)/(x+1))^(2*j+1)) / (2*(j:ℝ)+1)

def tailBound (x : ℝ) (n : ℕ) : ℝ :=
  let z := (x-1)/(x+1)
  2*z^(2*n+1) / ((2*(n:ℝ)+1) * (1-z^2))

end ParametricKimura
