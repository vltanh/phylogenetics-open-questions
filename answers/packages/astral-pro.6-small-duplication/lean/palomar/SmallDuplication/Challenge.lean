module
public import SmallDuplication.Hierarchy
public section

namespace SmallDuplicationChallenge
open MeasureTheory SmallDuplication
open scoped BigOperators

section
open SmallDuplication
theorem lower_margin_moments {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (S : Quartet n → Split)
    (D : Distances n) (R : Rates) (h : DLCoalLaws C S D R) (hp : ValidParameters D R)
    (Q : Quartet n) (b : Split) (hb : b ≠ S Q) :
    Integrable (fun ω => lowerMargin (C.family ω) S Q b) C.law ∧
    Integrable (fun ω => (lowerMargin (C.family ω) S Q b)^2) C.law ∧
    delta D R ≤ (∫ ω, lowerMargin (C.family ω) S Q b ∂C.law) ∧
    (∫ ω, (lowerMargin (C.family ω) S Q b)^2 ∂C.law) ≤ secondBound D R := by
  sorry
end

section
open SmallDuplication
theorem positive_duplication_interval {n : ℕ} (D : Distances n) (R : Rates)
    (hp : ValidParameters D R) :
    0 < rateLimit D R ∧ (R.duplication < rateLimit D R → 0 < delta D R) := by
  sorry
end

section
open SmallDuplication
theorem complete_sorting_conditioning {Ω : Type} [MeasurableSpace Ω]
    (law : Measure Ω) [IsProbabilityMeasure law] (sorted daughterBounds : Set Ω)
    (hSorted : MeasurableSet sorted) (hBounds : MeasurableSet daughterBounds)
    (hImplies : sorted ⊆ daughterBounds) (hPositive : 0 < (law daughterBounds).toReal)
    {r : ℕ} (integrated : Fin r → ℝ) (hIntegrated : ∀ i, 0 ≤ integrated i)
    (hProduct : (law sorted).toReal = ∏ i, (1 - Real.exp (-integrated i))) :
    1 - (law (sorted ∩ daughterBounds)).toReal / (law daughterBounds).toReal ≤
      min 1 (∑ i, Real.exp (-integrated i)) := by
  sorry
end

section
open SmallDuplication
theorem poisson_gap_expectation (r gamma t : ℝ) (hr : 0 ≤ r) (hg : 0 < gamma)
    (ht : 0 < t) :
    poissonGapDecay r gamma t =
      Real.exp (-(r + gamma) * t) +
      2 * r * (∫ u in (0 : ℝ)..t, Real.exp (-(r + gamma) * u)) +
      r^2 * (∫ u in (0 : ℝ)..t, (t - u) * Real.exp (-(r + gamma) * u)) := by
  sorry
end

section
open SmallDuplication
theorem low_ils_region_nonempty {n : ℕ} (D : Distances n) (R : Rates)
    (P : CalendarPaths n) (hp : ValidParameters D R)
    (hLoss : R.loss * D.height * (secondBound D R + physicalCopyMean D R) < 1) :
    ∃ gamma : ℝ, 0 < gamma ∧ 0 < fastMargin D R P gamma := by
  sorry
end

section
open SmallDuplication
theorem sorted_split {v n : ℕ} {G : GeneTree v n} {S : Quartet n → Split} {T : Hierarchy S}
    (g : IsBinaryTree G) (H : SortedTree G T) (e : Edge G) (minE : RootMinimum e)
    (Q : Quartet n) (f : Fin 4 → Fin v) (s : Split) (ha : Admitted e Q f)
    (hd : Displays G f s) : s = S Q := by
  sorry
end

section
open SmallDuplication
theorem sorted_margin {n : ℕ} (F : Family n) (S : Quartet n → Split)
    (T : Hierarchy S) (H : SortedTree F.tree T)
    (Q : Quartet n) (b : Split) (hb : b ≠ S Q)
    (r : Option (Edge F.tree)) (hr : AllowedRoot F r) : 1 ≤ margin F r S Q b := by
  sorry
end

section
open SmallDuplication
theorem pointwise_lower_margin {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (S : Quartet n → Split)
    (D : Distances n) (R : Rates) (h : DLCoalLaws C S D R)
    (ω : Ω) (r : Option (Edge (C.family ω).tree)) (hr : AllowedRoot (C.family ω) r)
    (Q : Quartet n) (b : Split) (hb : b ≠ S Q) :
    lowerMargin (C.family ω) S Q b ≤ margin (C.family ω) r S Q b := by
  sorry
end

section
open SmallDuplication
theorem expected_quartet_margin {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (S : Quartet n → Split)
    (D : Distances n) (R : Rates) (h : DLCoalLaws C S D R) (hp : ValidParameters D R)
    (Q : Quartet n) (b : Split) (hb : b ≠ S Q)
    (r : (ω : Ω) → Option (Edge (C.family ω).tree))
    (hr : ∀ ω, AllowedRoot (C.family ω) (r ω))
    (hm : Integrable (fun ω => margin (C.family ω) (r ω) S Q b) C.law) :
    delta D R ≤ (∫ ω, margin (C.family ω) (r ω) S Q b ∂C.law) := by
  sorry
end

section
open SmallDuplication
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
end

section
open SmallDuplication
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
end

section
open SmallDuplication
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
end

section
open SmallDuplication
theorem from_history_margin_moments {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (S : Quartet n → Split) (D : Distances n)
    (R : Rates) (P : CalendarPaths n) (gamma : ℝ)
    (h : DLCoalLaws C S D R) (hp : ValidParameters D R) (hg : 0 < gamma)
    (low : SortedLaws C S D R P gamma) :
    (∀ w (Q : Quartet n) (b : Split), b ≠ S Q →
      ∀ r : Option (Edge (C.family w).tree), AllowedRoot (C.family w) r →
        fastLowerMargin C low.unsorted w ≤ margin (C.family w) r S Q b) ∧
    fastMargin D R P gamma ≤ (∫ w, fastLowerMargin C low.unsorted w ∂C.law) ∧
    (∫ w, (fastLowerMargin C low.unsorted w)^2 ∂C.law) ≤ secondBound D R := by
  sorry
end

section
open SmallDuplication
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
end

section
open SmallDuplication
theorem from_history_unrestricted_failure {Ω T : Type} [MeasurableSpace Ω] [Fintype T]
    {n k : ℕ} (C : CoupledDLCoal (Ω := Ω) n) (topology : T → Quartet n → Split)
    (target : T) (hinj : Function.Injective topology)
    (D : Distances n) (R : Rates) (P : CalendarPaths n) (gamma : ℝ)
    (h : DLCoalLaws C (topology target) D R) (hp : ValidParameters D R) (hg : 0 < gamma)
    (low : SortedLaws C (topology target) D R P gamma) (hk : 0 < k)
    (hMargin : 0 < fastMargin D R P gamma) (keepOnlyNonempty : Bool) :
    (independentFamilies C keepOnlyNonempty k
      {xs | Failure C topology target (fun _ => Set.univ) xs}).toReal ≤
      fastFailureBound D R P gamma k := by
  sorry
end

section
open SmallDuplication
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
end

section
open SmallDuplication
theorem from_history_restricted_failure {Ω T : Type} [MeasurableSpace Ω] [Fintype T]
    {n k : ℕ} (C : CoupledDLCoal (Ω := Ω) n) (topology : T → Quartet n → Split)
    (target : T) (hinj : Function.Injective topology)
    (D : Distances n) (R : Rates) (P : CalendarPaths n) (gamma : ℝ)
    (h : DLCoalLaws C (topology target) D R) (hp : ValidParameters D R) (hg : 0 < gamma)
    (low : SortedLaws C (topology target) D R P gamma) (hk : 0 < k)
    (hMargin : 0 < fastMargin D R P gamma) (keepOnlyNonempty : Bool)
    (candidates : (Fin k → Ω) → Set T)
    (hretains : ∀ xs, (∃ i, xs i ∈ completeMatch C (topology target)) →
      target ∈ candidates xs) :
    (independentFamilies C keepOnlyNonempty k
      {xs | Failure C topology target candidates xs}).toReal ≤
      fastFailureBound D R P gamma k + (1 - witnessProbability C D R)^k := by
  sorry
end

end SmallDuplicationChallenge
