module

public import PairwiseAmbiguity.Defs

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace PairwiseAmbiguity
open Finset
open scoped Classical

variable {I J : Type} [Fintype I]

/-- Histogram of a word and its product mass. -/
def histogram {m : ℕ} (x : Fin m → I) (i : I) : ℕ :=
  ∑ t, if x t = i then 1 else 0

def productMass (p : I → ℝ) {m : ℕ} (x : Fin m → I) : ℝ := ∏ t, p (x t)

def fiberMass (p : I → ℝ) (m : ℕ) (h : I → ℕ) : ℝ :=
  ∑ x : Fin m → I, if histogram x = h then productMass p x else 0

def featureCount (f : I → J → ℕ) (h : I → ℕ) (j : J) : ℕ :=
  ∑ i, h i * f i j

def featureMean (f : I → J → ℕ) (p : I → ℝ) (j : J) : ℝ :=
  ∑ i, p i * f i j

def observable (f : I → J → ℕ) {m : ℕ} (x : Fin m → I) (j : J) : ℕ :=
  ∑ t, f (x t) j

def risk (f : I → J → ℕ) (p q : I → ℝ) (m : ℕ) (test : (J → ℕ) → ℝ) : ℝ :=
  ∑ x : Fin m → I, (productMass p x * test (observable f x) +
    productMass q x * (1 - test (observable f x)))

def law (p : I → ℝ) : Prop := (∀ i, 0 < p i) ∧ ∑ i, p i = 1

def central (p : I → ℝ) (K : ℝ) (m : ℕ) (h : I → ℕ) : Prop :=
  (∑ i, h i) = m ∧ ∀ i, 0 < h i ∧ |(h i : ℝ) - m * p i| ≤ K * Real.sqrt m

abbrev Grid (pivot : I) (m : ℕ) :=
  {i : I // i ≠ pivot} → Fin ⌈Real.sqrt m⌉₊

end PairwiseAmbiguity
