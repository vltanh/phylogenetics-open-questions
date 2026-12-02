module
public import SmallDuplication.Defs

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

end SmallDuplicationChallenge
