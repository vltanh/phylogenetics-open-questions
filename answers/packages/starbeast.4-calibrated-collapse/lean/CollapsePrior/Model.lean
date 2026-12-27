module

public import Mathlib

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory

namespace CollapsePrior

abbrev Partition (n : ℕ) := Finset (Finset (Fin n))
abbrev Gap (n : ℕ) := Fin (n - 1)
abbrev Cut (n : ℕ) := Gap n → Bool

/-- The blocks are nonempty and every individual belongs to exactly one block. -/
def IsPartition {n : ℕ} (P : Partition n) : Prop :=
  (∀ B ∈ P, B.Nonempty) ∧
  ∀ i : Fin n, ∃! B : Finset (Fin n), B ∈ P ∧ i ∈ B

/-- The gaps of a permuted ordering are indexed by the position on their left. -/
def ShareRun {n : ℕ} (s : Equiv.Perm (Fin n)) (cut : Cut n) (a b : Fin n) : Prop :=
  ∀ j : Gap n, min (s.symm a).val (s.symm b).val ≤ j.val →
    j.val < max (s.symm a).val (s.symm b).val → cut j = false

/-- The run partition of a permutation with a given cut pattern. -/
def Realizes {n : ℕ} (s : Equiv.Perm (Fin n)) (cut : Cut n) (P : Partition n) : Prop :=
  ∀ a b : Fin n, ShareRun s cut a b ↔ ∃ B ∈ P, a ∈ B ∧ b ∈ B

def Contiguous {n : ℕ} (s : Equiv.Perm (Fin n)) (P : Partition n) : Prop :=
  ∀ B ∈ P, ∀ a b j : Fin n, a ∈ B → b ∈ B →
    min (s.symm a).val (s.symm b).val ≤ j.val →
    j.val ≤ max (s.symm a).val (s.symm b).val → s j ∈ B

noncomputable def CutMass {n : ℕ} (q : ℝ≥0∞) (cut : Cut n) : ℝ≥0∞ :=
  ∏ j : Gap n, if cut j then 1 - q else q

noncomputable def OrderPartitionMass {n : ℕ} (q : ℝ≥0∞)
    (s : Equiv.Perm (Fin n)) (P : Partition n) : ℝ≥0∞ := by
  classical
  exact ∑ cut : Cut n, if Realizes s cut P then CutMass q cut else 0

noncomputable def InducedPartitionMass {n : ℕ} (q : ℝ≥0∞) (P : Partition n) : ℝ≥0∞ :=
  (∑ s : Equiv.Perm (Fin n), OrderPartitionMass q s P) / (n.factorial : ℝ≥0∞)

noncomputable def ClosedPartitionMass {n : ℕ} (q : ℝ≥0∞) (P : Partition n) : ℝ≥0∞ :=
  let compatibleOrders : ℕ := P.card.factorial * (∏ B ∈ P, B.card.factorial)
  (compatibleOrders : ℝ≥0∞) / (n.factorial : ℝ≥0∞) *
    q ^ (n - P.card) * (1 - q) ^ (P.card - 1)

noncomputable def CompatibleOrders {n : ℕ} (P : Partition n) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter (fun s => Contiguous s P)

noncomputable def HeightCut {n : ℕ} (ε : ℝ) (h : Gap n → ℝ) : Cut n :=
  fun j => decide (ε < h j)

def AllowedInterval (ε : ℝ) (cut : Bool) : Set ℝ :=
  if cut then Set.Ioi ε else Set.Icc 0 ε

variable {X Θ β : Type*} [MeasurableSpace X] [MeasurableSpace Θ] [MeasurableSpace β]

def Fibre (C : X → β) (p : β) : Set X := C ⁻¹' {p}

noncomputable def Calibrated (μ : Measure X) (C : X → β) (π : β → ℝ≥0∞) : Measure X :=
  μ.withDensity fun x => π (C x) / μ (Fibre C (C x))

end CollapsePrior
