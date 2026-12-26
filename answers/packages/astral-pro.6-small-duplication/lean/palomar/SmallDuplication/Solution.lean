module
public import SmallDuplication.Top
public import SmallDuplication.Decay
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
    (∫ ω, (lowerMargin (C.family ω) S Q b)^2 ∂C.law) ≤ secondBound D R :=
  SmallDuplication.lower_margin_moments C S D R h hp Q b hb
end

section
open SmallDuplication
theorem positive_duplication_interval {n : ℕ} (D : Distances n) (R : Rates)
    (hp : ValidParameters D R) :
    0 < rateLimit D R ∧ (R.duplication < rateLimit D R → 0 < delta D R) :=
  SmallDuplication.positive_duplication_interval D R hp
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
      min 1 (∑ i, Real.exp (-integrated i)) :=
  SmallDuplication.complete_sorting_conditioning law sorted daughterBounds hSorted hBounds hImplies hPositive integrated hIntegrated hProduct
end

section
open SmallDuplication
theorem poisson_gap_expectation (r gamma t : ℝ) (hr : 0 ≤ r) (hg : 0 < gamma)
    (ht : 0 < t) :
    poissonGapDecay r gamma t =
      Real.exp (-(r + gamma) * t) +
      2 * r * (∫ u in (0 : ℝ)..t, Real.exp (-(r + gamma) * u)) +
      r^2 * (∫ u in (0 : ℝ)..t, (t - u) * Real.exp (-(r + gamma) * u)) :=
  SmallDuplication.poisson_gap_expectation r gamma t hr hg ht
end

section
open SmallDuplication
theorem low_ils_region_nonempty {n : ℕ} (D : Distances n) (R : Rates)
    (P : CalendarPaths n) (hp : ValidParameters D R)
    (hLoss : R.loss * D.height * (secondBound D R + physicalCopyMean D R) < 1) :
    ∃ gamma : ℝ, 0 < gamma ∧ 0 < fastMargin D R P gamma :=
  SmallDuplication.low_ils_region_nonempty D R P hp hLoss
end

section
open SmallDuplication
theorem sorted_split {v n : ℕ} {G : GeneTree v n} {S : Quartet n → Split} {T : Hierarchy S}
    (g : IsBinaryTree G) (H : SortedTree G T) (e : Edge G) (minE : RootMinimum e)
    (Q : Quartet n) (f : Fin 4 → Fin v) (s : Split) (ha : Admitted e Q f)
    (hd : Displays G f s) : s = S Q :=
  SmallDuplication.sorted_split g H e minE Q f s ha hd
end

section
open SmallDuplication
theorem sorted_margin {n : ℕ} (F : Family n) (S : Quartet n → Split)
    (T : Hierarchy S) (H : SortedTree F.tree T)
    (Q : Quartet n) (b : Split) (hb : b ≠ S Q)
    (r : Option (Edge F.tree)) (hr : AllowedRoot F r) : 1 ≤ margin F r S Q b :=
  SmallDuplication.sorted_margin F S T H Q b hb r hr
end

section
open SmallDuplication
theorem pointwise_lower_margin {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (S : Quartet n → Split)
    (D : Distances n) (R : Rates) (h : DLCoalLaws C S D R)
    (ω : Ω) (r : Option (Edge (C.family ω).tree)) (hr : AllowedRoot (C.family ω) r)
    (Q : Quartet n) (b : Split) (hb : b ≠ S Q) :
    lowerMargin (C.family ω) S Q b ≤ margin (C.family ω) r S Q b :=
  SmallDuplication.pointwise_lower_margin C S D R h ω r hr Q b hb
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
    delta D R ≤ (∫ ω, margin (C.family ω) (r ω) S Q b ∂C.law) :=
  SmallDuplication.expected_quartet_margin C S D R h hp Q b hb r hr hm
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
      failureBound D R k :=
  SmallDuplication.unrestricted_failure_probability C topology target hinj D R h hp hk hδ keepOnlyNonempty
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
      failureBound D R k + (1 - witnessProbability C D R)^k :=
  SmallDuplication.restricted_failure_probability C topology target hinj D R h hp hk hδ keepOnlyNonempty candidates hretains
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
    (∫ w, (fastLowerMargin C low.unsorted w)^2 ∂C.law) ≤ secondBound D R :=
  SmallDuplication.low_ils_margin_moments C S D R P gamma h hp hg low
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
    (∫ w, (fastLowerMargin C low.unsorted w)^2 ∂C.law) ≤ secondBound D R :=
  SmallDuplication.from_history_margin_moments C S D R P gamma h hp hg low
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
      fastFailureBound D R P gamma k :=
  SmallDuplication.low_ils_unrestricted_failure C topology target hinj D R P gamma h hp hg low hk hMargin keepOnlyNonempty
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
      fastFailureBound D R P gamma k :=
  SmallDuplication.from_history_unrestricted_failure C topology target hinj D R P gamma h hp hg low hk hMargin keepOnlyNonempty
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
      fastFailureBound D R P gamma k + (1 - witnessProbability C D R)^k :=
  SmallDuplication.low_ils_restricted_failure C topology target hinj D R P gamma h hp hg low hk hMargin keepOnlyNonempty candidates hretains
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
      fastFailureBound D R P gamma k + (1 - witnessProbability C D R)^k :=
  SmallDuplication.from_history_restricted_failure C topology target hinj D R P gamma h hp hg low hk hMargin keepOnlyNonempty candidates hretains
end

end SmallDuplicationChallenge
