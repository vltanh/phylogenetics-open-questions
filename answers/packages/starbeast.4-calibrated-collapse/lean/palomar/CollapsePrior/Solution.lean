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

/-- Lemma 1. The conditional cut pattern is uniquely prescribed by the block boundaries. -/
theorem unique_cut_pattern {n : ℕ} {P : Partition n} (hP : IsPartition P)
    (s : Equiv.Perm (Fin n)) :
    (∃! cut : Cut n, Realizes s cut P) ↔ Contiguous s P := by
  sorry

/-- Lemma 1. The order probability for a specified partition is constant on compatible orders. -/
theorem compatible_order_mass {n : ℕ} (hn : 1 ≤ n) {P : Partition n}
    (hP : IsPartition P) (s : Equiv.Perm (Fin n)) (hs : Contiguous s P)
    (q : ℝ≥0∞) (hq : 0 < q) (hq1 : q < 1) :
    OrderPartitionMass q s P = q ^ (n - P.card) * (1 - q) ^ (P.card - 1) := by
  sorry

/-- Lemma 1. Exact mass of a specified partition under the independent-gap model. -/
theorem induced_partition_mass {n : ℕ} (hn : 1 ≤ n) {P : Partition n}
    (hP : IsPartition P) (q : ℝ≥0∞) (hq : 0 < q) (hq1 : q < 1) :
    InducedPartitionMass q P = ClosedPartitionMass q P ∧
      0 < InducedPartitionMass q P := by
  sorry


/-- Lemma 1. Conditional on the partition, every compatible order has the same mass. -/
theorem uniform_conditional_order {n : ℕ} (hn : 1 ≤ n) {P : Partition n}
    (hP : IsPartition P) (s : Equiv.Perm (Fin n)) (hs : Contiguous s P)
    (q : ℝ≥0∞) (hq : 0 < q) (hq1 : q < 1) :
    (OrderPartitionMass q s P / (n.factorial : ℝ≥0∞)) / InducedPartitionMass q P =
      1 / ((P.card.factorial * (∏ B ∈ P, B.card.factorial) : ℕ) : ℝ≥0∞) := by
  sorry

noncomputable def HeightCut {n : ℕ} (ε : ℝ) (h : Gap n → ℝ) : Cut n :=
  fun j => decide (ε < h j)

def AllowedInterval (ε : ℝ) (cut : Bool) : Set ℝ :=
  if cut then Set.Ioi ε else Set.Icc 0 ε

/-- Lemma 1. Given a compatible order, conditioning the independent height law makes
the heights independent with their respective truncated laws. -/
theorem conditional_height_rectangles {n : ℕ} (hn : 1 ≤ n) {P : Partition n}
    (hP : IsPartition P) (s : Equiv.Perm (Fin n)) (cut : Cut n)
    (hc : Realizes s cut P) (ε : ℝ) (hε : 0 < ε) (law : Measure ℝ)
    (hlaw : law Set.univ = 1) (hproper : law (Set.Ici 0) = 1)
    (hq : 0 < law (Set.Icc 0 ε)) (hq1 : law (Set.Icc 0 ε) < 1)
    (E : Gap n → Set ℝ) (hE : ∀ j, MeasurableSet (E j)) :
    let joint := Measure.pi (fun _ : Gap n => law)
    let fibre := {h : Gap n → ℝ | Realizes s (HeightCut ε h) P}
    joint (Set.pi Set.univ E ∩ fibre) / joint fibre =
      ∏ j : Gap n, law (E j ∩ AllowedInterval ε (cut j)) /
        law (AllowedInterval ε (cut j)) := by
  sorry

variable {X Θ β : Type*} [MeasurableSpace X] [MeasurableSpace Θ] [MeasurableSpace β]

def Fibre (C : X → β) (p : β) : Set X := C ⁻¹' {p}

noncomputable def Calibrated (μ : Measure X) (C : X → β) (π : β → ℝ≥0∞) : Measure X :=
  μ.withDensity fun x => π (C x) / μ (Fibre C (C x))

/-- Theorem 2. Replacing the finite partition marginal preserves conditional state laws. -/
theorem calibrated_fibre [Fintype β] [MeasurableSingletonClass β]
    (μ : Measure X) (C : X → β) (hC : Measurable C)
    (hprob : μ Set.univ = 1) (hpos : ∀ p, 0 < μ (Fibre C p))
    (π : β → ℝ≥0∞) (hπ : ∑ p, π p = 1) :
    Calibrated μ C π Set.univ = 1 ∧
      (∀ p, Calibrated μ C π (Fibre C p) = π p) ∧
      ∀ p (E : Set X), MeasurableSet E →
        Calibrated μ C π (E ∩ Fibre C p) = π p / μ (Fibre C p) * μ (E ∩ Fibre C p) := by
  sorry

/-- Theorem 2. The tilted law stays measurable in the hyperparameter and preserves its
distribution. The joint probability of each partition and hyperparameter event factors. -/
theorem calibrated_hyperprior [Fintype β] [MeasurableSingletonClass β]
    (ν : Measure Θ) (hν : ν Set.univ = 1)
    (μ : Θ → Measure X) (hμ : ∀ E : Set X, MeasurableSet E → Measurable (fun θ => μ θ E))
    (C : X → β) (hC : Measurable C)
    (hprob : ∀ θ, μ θ Set.univ = 1) (hpos : ∀ θ p, 0 < μ θ (Fibre C p))
    (π : β → ℝ≥0∞) (hπ : ∑ p, π p = 1) :
    (∀ E : Set X, MeasurableSet E → Measurable (fun θ => Calibrated (μ θ) C π E)) ∧
      (∀ A : Set Θ, MeasurableSet A →
        (∫⁻ θ in A, Calibrated (μ θ) C π Set.univ ∂ν) = ν A) ∧
      ∀ (A : Set Θ), MeasurableSet A → ∀ p,
        (∫⁻ θ in A, Calibrated (μ θ) C π (Fibre C p) ∂ν) = ν A * π p := by
  sorry

/-- Theorem 2. Normalizing the joint prior times the likelihood gives a probability measure. -/
theorem normalized_posterior (prior : Measure X) (likelihood : X → ℝ≥0∞)
    (hL : Measurable likelihood) (hpos : 0 < ∫⁻ x, likelihood x ∂prior)
    (hfinite : (∫⁻ x, likelihood x ∂prior) < ∞) :
    (prior.withDensity fun x => likelihood x / (∫⁻ y, likelihood y ∂prior)) Set.univ = 1 := by
  sorry

end CollapsePrior
