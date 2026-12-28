module
public import TreeChoice.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TreeChoice
open Finset
open scoped Classical

def minimalCounts {K : Type} (P : Set (K → ℕ)) := {v | Minimal (· ∈ P) v}

def price {K : Type} [Fintype K] (w : K → ℝ) (v : K → ℕ) := ∑ k, v k * w k

def values {X B K : Type} [Fintype K] (P : X → B → Set (K → ℕ)) (w : K → ℝ)
    (x : X) (j : B) := sInf (price w '' P x j)

def orderOn {K : Type} [Fintype K] (V : Set (K → ℕ)) (w u : K → ℝ) :=
  ∀ p ∈ V, ∀ q ∈ V, price w p ≤ price w q ↔ price u p ≤ price u q

def pool {X B K : Type} (P : X → B → Set (K → ℕ)) :=
  ⋃ x, ⋃ j, minimalCounts (P x j)

def feasible {X B A : Type} (f : X → B) (r : X → A) := ∃ s : B → A, s ∘ f = r

end TreeChoice
