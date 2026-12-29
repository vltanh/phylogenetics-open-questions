import Mathlib

/-! Finite probability laws, rather than assumed martingale certificates. -/
noncomputable section
open scoped BigOperators

namespace SparseSPIn

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Observation (s : ι → ℕ) := Σ i, Fin (s i)
abbrev Counts (s : ι → ℕ) := Observation s → ℕ

def total (s : ι → ℕ) (c : Counts s) (i : ι) : ℕ := ∑ j, c ⟨i, j⟩

def factor (s : ι → ℕ) (c : Counts s) (i : ι) (j : Fin (s i)) : ℝ :=
  (s i : ℝ) * ((c ⟨i, j⟩ : ℝ) + 1) / ((total s c i : ℝ) + s i)

def bump (s : ι → ℕ) (c : Counts s) (x : Observation s) : Counts s :=
  Function.update c x (c x + 1)

def transition (s : ι → ℕ) (q : List (Observation s) → ι → ℝ)
    (h : List (Observation s)) (i : ι) : ℝ := q h i / s i

def expectedWealth (s : ι → ℕ) (q : List (Observation s) → ι → ℝ) :
    ℕ → List (Observation s) → Counts s → ℝ → ℝ
  | 0, _, _, w => w
  | t + 1, h, c, w => ∑ i, ∑ j : Fin (s i),
      transition s q h i *
        expectedWealth s q t (⟨i, j⟩ :: h) (bump s c ⟨i, j⟩)
          (w * factor s c i j)

def crossingProbability (s : ι → ℕ) (q : List (Observation s) → ι → ℝ)
    (a : ℝ) : ℕ → List (Observation s) → Counts s → ℝ → ℝ
  | 0, _, _, w => if a ≤ w then 1 else 0
  | t + 1, h, c, w => if a ≤ w then 1 else
      ∑ i, ∑ j : Fin (s i), transition s q h i *
        crossingProbability s q a t (⟨i, j⟩ :: h) (bump s c ⟨i, j⟩)
          (w * factor s c i j)

def pastCounts {N : ℕ} (s : ι → ℕ) (x : Fin N → Observation s)
    (t : Fin N) (a : Observation s) : ℕ :=
  (Finset.univ.filter fun k : Fin N => k.val < t.val ∧ x k = a).card

def pathWealth {N : ℕ} (s : ι → ℕ) (x : Fin N → Observation s) : ℝ :=
  ∏ t, factor s (pastCounts s x t) (x t).1 (x t).2

def fiberEvidence (s : ℕ) (c : Fin s → ℕ) : ℝ :=
  ((s ^ (∑ j, c j) * (s - 1).factorial * ∏ j, (c j).factorial : ℕ) : ℝ) /
    (((∑ j, c j) + s - 1).factorial : ℝ)

def closedEvidence (s : ι → ℕ) (c : Counts s) : ℝ :=
  ∏ i, fiberEvidence (s i) (fun j => c ⟨i, j⟩)

def finalCounts (s : ι → ℕ) : List (Observation s) → Counts s → Counts s
  | [], c => c
  | x :: rest, c => finalCounts s rest (bump s c x)

def runWealth (s : ι → ℕ) : List (Observation s) → Counts s → ℝ → ℝ
  | [], _, w => w
  | x :: rest, c, w => runWealth s rest (bump s c x) (w * factor s c x.1 x.2)

def upperRank {α : Type*} [Fintype α] (T : α → ℝ) (x : α) : ℕ :=
  (Finset.univ.filter fun y => T x ≤ T y).card

abbrev DNA := Fin 4
abbrev Word (n : ℕ) := Fin n → DNA

def u (a : DNA) : ℝ := if a.val < 2 then 1 else -1
def v (a : DNA) : ℝ := if a.val = 0 ∨ a.val = 3 then 1 else -1
def letterContrast {n : ℕ} (i : Fin n) (a : DNA) : ℝ :=
  if i.val = 0 then u a else v a
def wordContrast {n : ℕ} (x : Word n) : ℝ := ∏ i, letterContrast i (x i)
def complement (a : DNA) : DNA := Fin.rev a
def complementWord {n : ℕ} (x : Word n) : Word n := fun i => complement (x i)

def uniformMass (n : ℕ) : ℝ := 1 / (Fintype.card (Word n) : ℝ)
def perturbed {n : ℕ} (η : ℝ) (x : Word n) : ℝ :=
  uniformMass n * (1 + η * wordContrast x)

def sumCoordinates {n : ℕ} (f : Word n → ℝ) : List (Fin n) → Word n → ℝ
  | [], x => f x
  | i :: rest, x => ∑ a : DNA, sumCoordinates f rest (Function.update x i a)

def totalVariation {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  (∑ x, |p x - q x|) / 2

end SparseSPIn
