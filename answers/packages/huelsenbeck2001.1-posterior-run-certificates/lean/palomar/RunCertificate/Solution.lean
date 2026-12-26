import RunCertificate.Main

open scoped BigOperators ENNReal
open MeasureTheory RunCertificate

namespace RunCertificateChallenge

theorem marking_below_acceptance (wx wy W : ℝ) (hx : 0 < wx) (hxW : wx ≤ W)
    (hy : 0 ≤ wy) (hyW : wy ≤ W) :
    wy / W ≤ min 1 (wy / wx) :=
  RunCertificate.marking_below_acceptance wx wy W hx hxW hy hyW

theorem mark_law {X : Type} [MeasurableSpace X]
    (proposal : Measure X) [IsProbabilityMeasure proposal] (w : X → ℝ≥0∞)
    (hw : Measurable w) (W ρ : ℝ≥0∞) (hW : 0 < W) (hWfin : W ≠ ⊤)
    (hwW : ∀ᵐ x ∂proposal, w x ≤ W) (hZ : 0 < evidence proposal w)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    markLaw proposal w W ρ = (ρ * evidence proposal w / W) • posterior proposal w :=
  RunCertificate.mark_law proposal w hw W ρ hW hWfin hwW hZ hρ hρ₁

theorem marked_draws_and_runtime {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (π : Measure X) [IsProbabilityMeasure π]
    (α : ℝ≥0∞) (hα : 0 < α) (hα₁ : α ≤ 1)
    (step : ℕ → Ω → Option X) (fallback : X) (hs : MarkStepLaw μ π α step) :
    IID μ π (markedDraw step fallback) ∧
    (∀ m n : ℕ, μ {ω | n < markIndex step m ω} =
      ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j < m + 1),
        (Nat.choose n j : ℝ≥0∞) * α ^ j * (1 - α) ^ (n - j)) ∧
    (∀ m : ℕ, (∫⁻ ω, (markIndex step m ω : ℝ≥0∞) ∂μ) = ((m + 1 : ℕ) : ℝ≥0∞) / α) :=
  RunCertificate.marked_draws_and_runtime μ π α hα hα₁ step fallback hs

theorem optimal_partition_envelope {G : Type} [Fintype G] [Nonempty G]
    (p B r : G → ℝ) (hp : ∀ i, 0 < p i) (hB : ∀ i, 0 < B i)
    (hr : ∀ i, 0 < r i) (hs : ∑ i, r i = 1) :
    (∀ i, 0 < groupProposal p B i) ∧ (∑ i, groupProposal p B i = 1) ∧
    (∀ i, p i * B i / groupProposal p B i = optimalCap p B) ∧
    ∃ i, optimalCap p B ≤ p i * B i / r i :=
  RunCertificate.optimal_partition_envelope p B r hp hB hr hs

theorem anytime_certificate {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (π : Measure X) [IsProbabilityMeasure π]
    (Y : ℕ → Ω → X) (hiid : IID μ π Y) (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ < 1)
    (K : ℕ) (hK : 0 < K) (A : Fin K → Set X) (hm : ∀ i, MeasurableSet (A i)) :
    ENNReal.ofReal (1 - δ) ≤ μ {ω |
      ∀ j (i : Fin K) (h : ℝ),
        max 0 (|h - markedFrequency Y (A i) j ω| - radius K δ j) ≤
          |h - (π (A i)).toReal| ∧
        |h - (π (A i)).toReal| ≤
          |h - markedFrequency Y (A i) j ω| + radius K δ j} :=
  RunCertificate.anytime_certificate μ π Y hiid δ hδ hδ₁ K hK A hm

theorem hidden_mode_reversible (q η : ℝ) (hq : 0 < q) (hq₁ : q < 1)
    (hη : 0 < η) (hη₁ : η < 1) (hηq : η < q / (1 - q)) :
    (∀ x y, 0 < modeKernel q η x y) ∧ (∀ x, ∑ y, modeKernel q η x y = 1) ∧
    ∀ x y, modeTarget q x * modeKernel q η x y =
      modeTarget q y * modeKernel q η y x :=
  RunCertificate.hidden_mode_reversible q η hq hq₁ hη hη₁ hηq

theorem common_no_visit_records (q₀ q₁ η : ℝ) (hq₀ : 0 < q₀) (hqq : q₀ < q₁)
    (hq₁ : q₁ < 1) (hη : 0 < η) (hη₁ : η < 1)
    (hηq : η < q₀ / (1 - q₀)) (k n : ℕ) (starts : Fin k → Fin 3)
    (hstarts : ∀ i, starts i ≠ 2) :
    (∀ trace : Fin k → Fin n → Fin 3, (∀ i j, trace i j ≠ 2) →
      experimentMass q₀ η starts trace = experimentMass q₁ η starts trace ∧
      experimentMass q₁ η starts trace = ((1 - η) / 2) ^ (k * n)) ∧
    (∑ trace : Fin k → Fin n → Fin 3,
      if ∀ i j, trace i j ≠ 2 then experimentMass q₁ η starts trace else 0) =
        (1 - η) ^ (k * n) :=
  RunCertificate.common_no_visit_records q₀ q₁ η hq₀ hqq hq₁ hη hη₁ hηq k n starts hstarts

end RunCertificateChallenge
