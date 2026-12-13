module
public import SmallDuplication.LowILS

public noncomputable section

open scoped BigOperators
open MeasureTheory
open SmallDuplication

namespace SmallDuplicationChallenge

/-- The deterministically capped contribution before any ties are decided. -/
theorem pointwise_lower_margin {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (S : Quartet n → Split)
    (D : Distances n) (R : Rates) (h : DLCoalLaws C S D R)
    (ω : Ω) (r : Option (Edge (C.family ω).tree)) (hr : AllowedRoot (C.family ω) r)
    (Q : Quartet n) (b : Split) (hb : b ≠ S Q) :
    lowerMargin (C.family ω) S Q b ≤ margin (C.family ω) r S Q b := by
  sorry

/-- The lower score has the mean and second moment used by Chebyshev's inequality. -/
theorem lower_margin_moments {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (S : Quartet n → Split)
    (D : Distances n) (R : Rates) (h : DLCoalLaws C S D R) (hp : ValidParameters D R)
    (Q : Quartet n) (b : Split) (hb : b ≠ S Q) :
    Integrable (fun ω => lowerMargin (C.family ω) S Q b) C.law ∧
    Integrable (fun ω => (lowerMargin (C.family ω) S Q b)^2) C.law ∧
    delta D R ≤ (∫ ω, lowerMargin (C.family ω) S Q b ∂C.law) ∧
    (∫ ω, (lowerMargin (C.family ω) S Q b)^2 ∂C.law) ≤ secondBound D R := by
  sorry

/-- The expected quartet-margin claim in Theorem 1. -/
theorem expected_quartet_margin {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (S : Quartet n → Split)
    (D : Distances n) (R : Rates) (h : DLCoalLaws C S D R) (hp : ValidParameters D R)
    (Q : Quartet n) (b : Split) (hb : b ≠ S Q)
    (r : (ω : Ω) → Option (Edge (C.family ω).tree))
    (hr : ∀ ω, AllowedRoot (C.family ω) (r ω))
    (hm : Integrable (fun ω => margin (C.family ω) (r ω) S Q b) C.law) :
    delta D R ≤ (∫ ω, margin (C.family ω) (r ω) S Q b ∂C.law) := by
  sorry

/-- The finite-sample bound is uniform across all minimizing roots.
    The same bound holds with or without conditioning on nonemptiness. -/
theorem unrestricted_failure_probability {Ω T : Type} [MeasurableSpace Ω] [Fintype T]
    {n k : ℕ} (C : CoupledDLCoal (Ω := Ω) n) (topology : T → Quartet n → Split)
    (target : T) (hinj : Function.Injective topology)
    (D : Distances n) (R : Rates) (h : DLCoalLaws C (topology target) D R)
    (hp : ValidParameters D R) (hk : 0 < k) (hδ : 0 < delta D R)
    (keepOnlyNonempty : Bool) :
    (independentFamilies C keepOnlyNonempty k
      {xs | Failure C topology target (fun _ => Set.univ) xs}).toReal ≤
      failureBound D R k := by
  sorry

/-- The additional term applies to candidate rules retaining the complete
    matching inputs, including the paper's supplementary Algorithm 2. -/
theorem restricted_failure_probability {Ω T : Type} [MeasurableSpace Ω] [Fintype T]
    {n k : ℕ} (C : CoupledDLCoal (Ω := Ω) n) (topology : T → Quartet n → Split)
    (target : T) (hinj : Function.Injective topology)
    (D : Distances n) (R : Rates) (h : DLCoalLaws C (topology target) D R)
    (hp : ValidParameters D R) (hk : 0 < k) (hδ : 0 < delta D R)
    (keepOnlyNonempty : Bool) (candidates : (Fin k → Ω) → Set T)
    (hretains : ∀ xs, (∃ i, xs i ∈ completeMatch C (topology target)) →
      target ∈ candidates xs) :
    (independentFamilies C keepOnlyNonempty k
      {xs | Failure C topology target candidates xs}).toReal ≤
      failureBound D R k + (1 - witnessProbability C D R)^k := by
  sorry

/-- The explicit sufficient duplication-rate interval is nonempty. -/
theorem positive_duplication_interval {n : ℕ} (D : Distances n) (R : Rates)
    (hp : ValidParameters D R) :
    0 < rateLimit D R ∧ (R.duplication < rateLimit D R → 0 < delta D R) := by
  sorry

/-- Conditioning on every complete daughter coalescence preserves the
unconditioned lower bound on complete locus sorting. -/
theorem complete_sorting_conditioning {Ω : Type} [MeasurableSpace Ω]
    (law : Measure Ω) [IsProbabilityMeasure law] (sorted daughterBounds : Set Ω)
    (hSorted : MeasurableSet sorted) (hBounds : MeasurableSet daughterBounds)
    (hImplies : sorted ⊆ daughterBounds) (hPositive : 0 < (law daughterBounds).toReal)
    {r : ℕ} (integrated : Fin r → ℝ) (hIntegrated : ∀ i, 0 ≤ integrated i)
    (hProduct : (law sorted).toReal = ∏ i, (1 - Real.exp (-integrated i))) :
    1 - (law (sorted ∩ daughterBounds)).toReal / (law daughterBounds).toReal ≤
      min 1 (∑ i, Real.exp (-integrated i)) := by
  sorry

/-- Poisson gap contributions from no arrival, the two boundaries and
successive interior arrivals on a physical interval. -/
theorem poisson_gap_expectation (r gamma t : ℝ) (hr : 0 ≤ r) (hg : 0 < gamma)
    (ht : 0 < t) :
    poissonGapDecay r gamma t =
      Real.exp (-(r + gamma) * t) +
      2 * r * (∫ u in (0 : ℝ)..t, Real.exp (-(r + gamma) * u)) +
      r^2 * (∫ u in (0 : ℝ)..t, (t - u) * Real.exp (-(r + gamma) * u)) := by
  sorry

theorem low_ils_margin_moments {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (S : Quartet n → Split) (D : Distances n)
    (R : Rates) (P : CalendarPaths n) (gamma : ℝ)
    (h : DLCoalLaws C S D R) (hp : ValidParameters D R) (hg : 0 < gamma)
    (low : LowILSLaws C S D R P gamma) :
    (∀ w (Q : Quartet n) (b : Split), b ≠ S Q →
      ∀ r : Option (Edge (C.family w).tree), AllowedRoot (C.family w) r →
        fastLowerMargin C low.unsorted w ≤ margin (C.family w) r S Q b) ∧
    fastMargin D R P gamma ≤ (∫ w, fastLowerMargin C low.unsorted w ∂C.law) ∧
    (∫ w, (fastLowerMargin C low.unsorted w)^2 ∂C.law) ≤ secondBound D R := by
  sorry

theorem low_ils_region_nonempty {n : ℕ} (D : Distances n) (R : Rates)
    (P : CalendarPaths n) (hp : ValidParameters D R)
    (hLoss : R.loss * D.height * (secondBound D R + physicalCopyMean D R) < 1) :
    ∃ gamma : ℝ, 0 < gamma ∧ 0 < fastMargin D R P gamma := by
  sorry

theorem low_ils_unrestricted_failure {Ω T : Type} [MeasurableSpace Ω] [Fintype T]
    {n k : ℕ} (C : CoupledDLCoal (Ω := Ω) n) (topology : T → Quartet n → Split)
    (target : T) (hinj : Function.Injective topology)
    (D : Distances n) (R : Rates) (P : CalendarPaths n) (gamma : ℝ)
    (h : DLCoalLaws C (topology target) D R) (hp : ValidParameters D R) (hg : 0 < gamma)
    (low : LowILSLaws C (topology target) D R P gamma) (hk : 0 < k)
    (hMargin : 0 < fastMargin D R P gamma) (keepOnlyNonempty : Bool) :
    (independentFamilies C keepOnlyNonempty k
      {xs | Failure C topology target (fun _ => Set.univ) xs}).toReal ≤
      fastFailureBound D R P gamma k := by
  sorry

theorem low_ils_restricted_failure {Ω T : Type} [MeasurableSpace Ω] [Fintype T]
    {n k : ℕ} (C : CoupledDLCoal (Ω := Ω) n) (topology : T → Quartet n → Split)
    (target : T) (hinj : Function.Injective topology)
    (D : Distances n) (R : Rates) (P : CalendarPaths n) (gamma : ℝ)
    (h : DLCoalLaws C (topology target) D R) (hp : ValidParameters D R) (hg : 0 < gamma)
    (low : LowILSLaws C (topology target) D R P gamma) (hk : 0 < k)
    (hMargin : 0 < fastMargin D R P gamma) (keepOnlyNonempty : Bool)
    (candidates : (Fin k → Ω) → Set T)
    (hretains : ∀ xs, (∃ i, xs i ∈ completeMatch C (topology target)) →
      target ∈ candidates xs) :
    (independentFamilies C keepOnlyNonempty k
      {xs | Failure C topology target candidates xs}).toReal ≤
      fastFailureBound D R P gamma k + (1 - witnessProbability C D R)^k := by
  sorry

end SmallDuplicationChallenge
