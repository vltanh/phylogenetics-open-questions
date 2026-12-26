module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace ConditionalLocarna

noncomputable section

def arcWeight (z p : ℝ) : ℝ := 1 + z * Real.log p

def optimalScore {C : Type*} [Fintype C] [Nonempty C] (score : C → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty score

def clipped (q s : ℝ) : ℝ := max 0 (q - s)

def updateDistance (x y : ℝ) : ℝ := (x + y) / 2

def transitionCount {A : Type*} [DecidableEq A] {n : ℕ}
    (word : Fin (n + 1) → A) (a b : A) : ℕ :=
  (Finset.univ.filter fun i : Fin n =>
    word i.castSucc = a ∧ word i.succ = b).card

def markovMass {A : Type*} {n : ℕ} (mu : A → ℝ) (trans : A → A → ℝ)
    (word : Fin (n + 1) → A) : ℝ :=
  mu (word 0) * ∏ i : Fin n, trans (word i.castSucc) (word i.succ)

def typeClass {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ}
    (word : Fin (n + 1) → A) : Finset (Fin (n + 1) → A) := by
  classical
  exact Finset.univ.filter fun candidate => candidate 0 = word 0 ∧
    ∀ a b, transitionCount candidate a b = transitionCount word a b

def upperRankAt {R : Type*} [Fintype R] (scores : R → ℝ) (v : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun r => v ≤ scores r).card

end

end ConditionalLocarna
