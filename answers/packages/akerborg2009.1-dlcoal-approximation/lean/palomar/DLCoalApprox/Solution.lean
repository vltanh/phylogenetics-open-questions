import DLCoalApprox.PalomarDefs

open scoped BigOperators Topology
open MeasureTheory Filter

namespace DLCoalApproxChallenge

theorem exit_mass_counts (T : Locus) (h : admissible T) (k : ℕ) :
    exitMass T k = ((genealogyExit T).map fun (forest, p) =>
      if forest.length = k then p else 0).sum := by
  sorry

theorem daughter_count_certificate (a b : Locus)
    (ha : admissible a) (hb : admissible b) :
    0 < daughterMass a b ∧ (0 ≤ mismatch a b) ∧
    mismatch a b ≤ failureBound a b ∧
    failureBound a b ≤ 1 - completeMass a * completeMass b ∧
    1 - completeMass a * completeMass b ≤ exposure a + exposure b := by
  sorry

theorem truncated_exponential_bound (S : ℝ → ℝ) (ν length t : ℝ)
    (hν : 0 < ν) (ht : 0 ≤ t) (hlt : t ≤ length)
    (hmono : S length ≤ S t) (hS : 0 ≤ S length)
    (hlen : S length < 1) (htail : S t ≤ Real.exp (-t / ν)) :
    (S t - S length) / (1 - S length) ≤ Real.exp (-t / ν) := by
  sorry

theorem coupled_alignment_bound {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P]
    [MeasurableSingletonClass Y] (X X' : Ω → Y) (A : Set Ω)
    (hX : Measurable X) (hX' : Measurable X') (hA : MeasurableSet A)
    (K m : ℕ) (q r ν : ℝ)
    (coupled : (P {w | w ∈ A ∧ X w ≠ X' w}).toReal ≤
      K * q * r * ((3 * m - 4 : ℕ) : ℝ) * ν) :
    measurableTV (Measure.map X P) (Measure.map X' P) ≤
      defect P A + K * q * r * ((3 * m - 4 : ℕ) : ℝ) * ν := by
  sorry

theorem integrated_discount_bound (data : BirthDeathExposure)
    (ν : ℝ) (hν : 0 < ν)
    (fixed randomFixed randomRandom : ℝ)
    (hfixed : fixed ≤ data.countBound * Real.exp (-data.g / ν))
    (hmixed : randomFixed ≤ 6 * ν * data.copyBound * data.fixedDates.card)
    (hrandom : randomRandom ≤ data.pairBound * ν) :
    fixed + randomFixed + randomRandom ≤
      data.countBound * Real.exp (-data.g / ν) +
        (6 * data.copyBound * data.fixedDates.card + data.pairBound) * ν := by
  sorry

theorem short_mother_exact (z : ℚ) (hz : 0 < z) (hz₁ : z < 1) :
    mismatch (.branch z false (.tip 0) (.tip 1)) (.tip 2) = (2 / 3) * z := by
  sorry

theorem short_mother_integrated_lower (f : ℝ → ℝ) (ν c : ℝ)
    (hν : 0 < ν) (hc : 0 < c) (hb : ∀ s ∈ Set.Ioo 0 ν, c ≤ f s)
    (hi : IntervalIntegrable (fun s => (2/3) * f s * Real.exp (-s/ν)) volume 0 ν) :
    (2 / 3) * c * (1 - Real.exp (-1)) * ν ≤
      ∫ s in 0..ν, (2 / 3) * f s * Real.exp (-s/ν) := by
  sorry


noncomputable def variationL1 {Ω : Type} [MeasurableSpace Ω]
    (μ ν : Measure Ω) : ℝ :=
  sSup {x : ℝ | ∃ f : Ω → ℝ, Measurable f ∧ (∀ w, |f w| ≤ 1) ∧
    x = |(∫ w, f w ∂μ) - ∫ w, f w ∂ν|}

theorem expected_posterior_error {Y X : Type}
    [Fintype Y] [MeasurableSpace X]
    (p q : Y → ℝ) (P Q : Y → Measure X)
    (hP : ∀ y, IsProbabilityMeasure (P y)) (hQ : ∀ y, IsProbabilityMeasure (Q y))
    (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y)
    (ε : ℝ)
    (hjoint : (∑ y, variationL1
      (ENNReal.ofReal (p y) • P y) (ENNReal.ofReal (q y) • Q y)) ≤ 2 * ε)
    (hmarg : (∑ y, |p y - q y|) ≤ 2 * ε) :
    (∑ y, p y * measurableTV (P y) (Q y)) ≤ 2 * ε := by
  sorry

end DLCoalApproxChallenge
