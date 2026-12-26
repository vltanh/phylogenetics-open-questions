module

public import CollapsePrior.Model

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory

namespace CollapsePrior

variable {n : ℕ} {P : Partition n}
variable {X Θ β : Type*} [MeasurableSpace X] [MeasurableSpace Θ] [MeasurableSpace β]

theorem unique_cut_pattern (hP : IsPartition P) (s : Equiv.Perm (Fin n)) :
    (∃! cut : Cut n, Realizes s cut P) ↔ Contiguous s P := by
  sorry

theorem compatible_order_mass (hn : 1 ≤ n) (hP : IsPartition P)
    (s : Equiv.Perm (Fin n)) (hs : Contiguous s P)
    (q : ℝ≥0∞) (_hq : 0 < q) (_hq1 : q < 1) :
    OrderPartitionMass q s P = q ^ (n - P.card) * (1 - q) ^ (P.card - 1) := by
  sorry

theorem exists_compatible_order (hP : IsPartition P) : ∃ s : Equiv.Perm (Fin n), Contiguous s P := by
  sorry

theorem induced_partition_mass_by_count (hn : 1 ≤ n) (hP : IsPartition P)
    (q : ℝ≥0∞) (hq : 0 < q) (hq1 : q < 1) :
    InducedPartitionMass q P = ((CompatibleOrders P).card : ℝ≥0∞) / n.factorial *
      (q ^ (n - P.card) * (1 - q) ^ (P.card - 1)) := by
  sorry

theorem induced_partition_mass_pos (hn : 1 ≤ n) (hP : IsPartition P)
    (q : ℝ≥0∞) (hq : 0 < q) (hq1 : q < 1) : 0 < InducedPartitionMass q P := by
  sorry

theorem uniform_conditional_order_by_count (hn : 1 ≤ n) (hP : IsPartition P)
    (s : Equiv.Perm (Fin n)) (hs : Contiguous s P)
    (q : ℝ≥0∞) (hq : 0 < q) (hq1 : q < 1) :
    (OrderPartitionMass q s P / (n.factorial : ℝ≥0∞)) / InducedPartitionMass q P =
      1 / ((CompatibleOrders P).card : ℝ≥0∞) := by
  sorry

theorem conditional_height_rectangles {n : ℕ} (_hn : 1 ≤ n) {P : Partition n}
    (_hP : IsPartition P) (s : Equiv.Perm (Fin n)) (cut : Cut n)
    (hc : Realizes s cut P) (ε : ℝ) (_hε : 0 < ε) (law : Measure ℝ)
    (hlaw : law Set.univ = 1) (hproper : law (Set.Ici 0) = 1)
    (_hq : 0 < law (Set.Icc 0 ε)) (_hq1 : law (Set.Icc 0 ε) < 1)
    (E : Gap n → Set ℝ) (_hE : ∀ j, MeasurableSet (E j)) :
    let joint := Measure.pi (fun _ : Gap n => law)
    let fibre := {h : Gap n → ℝ | Realizes s (HeightCut ε h) P}
    joint (Set.pi Set.univ E ∩ fibre) / joint fibre =
      ∏ j : Gap n, law (E j ∩ AllowedInterval ε (cut j)) /
        law (AllowedInterval ε (cut j)) := by
  sorry

theorem calibrated_fibre [Fintype β] [MeasurableSingletonClass β]
    (μ : Measure X) (C : X → β) (hC : Measurable C)
    (hprob : μ Set.univ = 1) (hpos : ∀ p, 0 < μ (Fibre C p))
    (π : β → ℝ≥0∞) (hπ : ∑ p, π p = 1) :
    Calibrated μ C π Set.univ = 1 ∧
      (∀ p, Calibrated μ C π (Fibre C p) = π p) ∧
      ∀ p (E : Set X), MeasurableSet E →
        Calibrated μ C π (E ∩ Fibre C p) = π p / μ (Fibre C p) * μ (E ∩ Fibre C p) := by
  sorry

theorem calibrated_hyperprior [Fintype β] [MeasurableSingletonClass β]
    (ν : Measure Θ) (_hν : ν Set.univ = 1)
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

theorem normalized_posterior (prior : Measure X) (likelihood : X → ℝ≥0∞)
    (hL : Measurable likelihood) (hpos : 0 < ∫⁻ x, likelihood x ∂prior)
    (hfinite : (∫⁻ x, likelihood x ∂prior) < ∞) :
    (prior.withDensity fun x => likelihood x / (∫⁻ y, likelihood y ∂prior)) Set.univ = 1 := by
  sorry

end CollapsePrior
