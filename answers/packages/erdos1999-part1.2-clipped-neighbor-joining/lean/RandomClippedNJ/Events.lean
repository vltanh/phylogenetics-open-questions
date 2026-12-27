module
public import RandomClippedNJ.Bits
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomClippedNJ
open Finset Filter
open scoped Classical

def smoothed {L : ℕ} (a ρ : ℝ) (z : Fin L → Bool) :=
  bitMean (mixedBits ρ z) (fun x => clipped a L ((bitCount x : ℝ)/L))

def clippedTable {n : ℕ} (a : ℝ) (L : ℕ) (m : Fin n → Fin n → ℝ) (i j : Fin n) :=
  clipped a L (m i j)

def allWrong {n : ℕ} (d : Fin n → Fin n → ℝ) (cherry : Fin n → Fin n → Prop) : Prop :=
  ∀ k l, k ≠ l → (∀ i j, i ≠ j → score d k l ≤ score d i j) → ¬ cherry k l

def wrongMass {X : Type} [Fintype X] (w : X → ℝ) {n : ℕ}
    (d : X → Fin n → Fin n → ℝ) (cherry : X → Fin n → Fin n → Prop) :=
  ∑ x ∈ univ.filter (fun x => allWrong (d x) (cherry x)), w x

def marginEvent {n : ℕ} (d D : Fin n → Fin n → ℝ) (cherry : Fin n → Fin n → Prop)
    (c u v : ℝ) : Prop :=
  (∀ i, |averageRow d i - averageRow D i| ≤ u) ∧
  (∀ k l, cherry k l → 6*c-c/4 ≤ d k l) ∧
  (∀ k l, cherry k l → ∃ i j, i ≠ j ∧ d i j ≤ 5*c+c/4 ∧
    averageRow D k - averageRow D i ≤ v ∧ averageRow D l - averageRow D j ≤ v)

end RandomClippedNJ
