import Mathlib

open scoped BigOperators

namespace SubtreeNet

abbrev Side (n : ℕ) := Finset (Fin n)
abbrev Weights (n : ℕ) := Side n → ℝ
abbrev Order (n : ℕ) := Fin n ≃ Fin n

noncomputable section

def opposite {n : ℕ} (A : Side n) : Side n := Finset.univ \ A

/-- Represent an unordered split by its side avoiding taxon 0. -/
def splitSide {n : ℕ} (A : Side n) : Prop :=
  A.Nonempty ∧ (opposite A).Nonempty ∧ ∀ i ∈ A, i.val ≠ 0

def isPendant {n : ℕ} (A : Side n) : Prop :=
  A.card = 1 ∨ (opposite A).card = 1

def crosses {n : ℕ} (R A : Side n) : Prop :=
  (R ∩ A).Nonempty ∧ (R \ A).Nonempty

def crossingIndicator {n : ℕ} (R A : Side n) : ℝ := by
  classical
  exact if crosses R A then 1 else 0

def splitWeights {n : ℕ} (w : Weights n) : Prop :=
  (∀ A, 0 ≤ w A) ∧ (∀ A, ¬ splitSide A → w A = 0)

def arc {n : ℕ} (order : Order n) (i j : Fin n) : Side n :=
  Finset.univ.filter fun a => i < order.symm a ∧ order.symm a ≤ j

def admits {n : ℕ} (order : Order n) (A : Side n) : Prop :=
  ∃ i j, i < j ∧ (A = arc order i j ∨ A = opposite (arc order i j))

def circular {n : ℕ} (w : Weights n) : Prop :=
  ∃ order : Order n, ∀ A, w A ≠ 0 → admits order A

def mSets (n m : ℕ) : Finset (Side n) :=
  (Finset.univ : Side n).powersetCard m

def diversity {n : ℕ} (w : Weights n) (R : Side n) : ℝ := by
  classical
  exact ∑ A : Side n, if crosses R A then w A else 0

/-- The pair matrix has zero diagonal, even for an arbitrary input table. -/
def project {n : ℕ} (m : ℕ) (D : Side n → ℝ) (i j : Fin n) : ℝ :=
  if i = j then 0 else
    ∑ R ∈ mSets n m, if i ∈ R ∧ j ∈ R then D R else 0

def countSide (size m : ℕ) : ℝ :=
  if 2 ≤ size then (Nat.choose (size - 2) (m - 2) : ℝ) else 0

def coefficient {n : ℕ} (m : ℕ) (A : Side n) : ℝ :=
  (countSide A.card m + countSide (opposite A).card m) / 2

def pendantShift {n : ℕ} (m : ℕ) (A : Side n) (i : Fin n) : ℝ :=
  ((Nat.choose (n - 2) (m - 2) : ℝ) -
    countSide (if i ∈ A then A.card else (opposite A).card) m) / 2

def cut {n : ℕ} (A : Side n) (i j : Fin n) : ℝ := by
  classical
  exact if (i ∈ A ↔ j ∈ A) then 0 else 1

def pairMetric {n : ℕ} (w : Weights n) (i j : Fin n) : ℝ :=
  ∑ A : Side n, w A * cut A i j

/-- Fix the label of a taxon and advance one position on a circular order. -/
def next {n : ℕ} (order : Order n) (i : Fin n) : Fin n :=
  order ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

def boundary {n : ℕ} (s : Fin n → Fin n → ℝ) (a a' b b' : Fin n) : ℝ :=
  (s a b + s a' b' - s a b' - s a' b) / 2

def membershipBit {n : ℕ} (R : Side n) (x : Fin n) : ℝ :=
  if x ∈ R then 1 else 0

def boundaryEntry {n : ℕ} (R : Side n) (a a' b b' : Fin n) : ℝ :=
  (membershipBit R a - membershipBit R a') *
    (membershipBit R b - membershipBit R b') / 2

def pendant {n : ℕ} (i : Fin n) : Side n :=
  if i.val = 0 then opposite {i} else {i}

def invisibleMass {n : ℕ} (m : ℕ) (w : Weights n) : ℝ := by
  classical
  exact ∑ A : Side n, if coefficient m A = 0 then w A else 0

def canonical {n : ℕ} (m : ℕ) (w : Weights n) : Weights n := fun A => by
  classical
  exact if ¬ splitSide A then 0 else if isPendant A then w A + invisibleMass m w / (m : ℝ)
    else if coefficient m A > 0 then w A else 0

def sameTable {n : ℕ} (m : ℕ) (w v : Weights n) : Prop :=
  ∀ R, R.card = m → diversity w R = diversity v R

end

end SubtreeNet
