module
public import SmallDuplication.Defs

@[expose] public noncomputable section

open scoped BigOperators
open MeasureTheory

namespace SmallDuplication

structure CalendarPaths (n : ℕ) where
  path : Fin n → List ℝ
  positive : ∀ x, ∀ t ∈ path x, 0 < t

def poissonGapDecay (r gamma t : ℝ) : ℝ :=
  let c := r + gamma
  let a := 1 - Real.exp (-c * t)
  Real.exp (-c * t) + 2 * r * a / c + r^2 * (t / c - a / c^2)

def physicalCopyMean {n : ℕ} (D : Distances n) (R : Rates) : ℝ :=
  ∑ x, Real.exp (R.duplication * D.path x)

def pathGapBound {n : ℕ} (D : Distances n) (R : Rates) (P : CalendarPaths n)
    (gamma : ℝ) : ℝ :=
  ∑ x, Real.exp (R.duplication * D.path x) *
    ((P.path x).map (poissonGapDecay (2 * R.duplication) gamma)).sum

def fastMargin {n : ℕ} (D : Distances n) (R : Rates) (P : CalendarPaths n)
    (gamma : ℝ) : ℝ :=
  let b := physicalCopyMean D R
  let M := secondBound D R
  1 - R.loss * D.height * (M + b) -
    Real.sqrt ((M + 2 * b + 1) * pathGapBound D R P gamma)

def fastFailureBound {n : ℕ} (D : Distances n) (R : Rates) (P : CalendarPaths n)
    (gamma : ℝ) (k : ℕ) : ℝ :=
  secondBound D R / ((k : ℝ) * fastMargin D R P gamma ^ 2)

def lossEvent {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) : Set Ω :=
  {w | (C.family w).lossMark = true}

def copiesPlusOne {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (w : Ω) : ℝ :=
  (pureCount (C.family w) : ℝ) + 1

def fastLowerMargin {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (unsorted : Set Ω) (w : Ω) : ℝ := by
  classical
  exact if w ∉ lossEvent C ∪ unsorted then 1
    else if w ∈ nonemptyOutcomes C then -(pureCount (C.family w) : ℝ) else 0

/-- The bridge from realized locus histories and conditional coalescence.
The continuous-time law and the loss-free combinatorial bridge remain draft work. -/
structure LowILSLaws {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (S : Quartet n → Split)
    (D : Distances n) (R : Rates) (P : CalendarPaths n) (gamma : ℝ) where
  unsorted : Set Ω
  gapSum : Ω → ℝ
  measurable_loss : MeasurableSet (lossEvent C)
  measurable_unsorted : MeasurableSet unsorted
  gap_nonneg : ∀ w, 0 ≤ gapSum w
  gap_integrable : Integrable gapSum C.law
  spine_expectation : (∫ w, gapSum w ∂C.law) ≤ pathGapBound D R P gamma
  loss_exposure :
    (∫ w in lossEvent C, copiesPlusOne C w ∂C.law) ≤
      R.loss * D.height * (secondBound D R + physicalCopyMean D R)
  sorting_condition :
    (∫ w in unsorted \ lossEvent C, copiesPlusOne C w ∂C.law) ≤
      ∫ w, copiesPlusOne C w * min 1 (gapSum w) ∂C.law
  sorted_nonempty : ∀ w, w ∉ lossEvent C ∪ unsorted → w ∈ nonemptyOutcomes C
  sorted_margin : ∀ w, w ∉ lossEvent C ∪ unsorted →
    ∀ (Q : Quartet n) (b : Split), b ≠ S Q →
    ∀ r : Option (Edge (C.family w).tree), AllowedRoot (C.family w) r →
      1 ≤ margin (C.family w) r S Q b

end SmallDuplication
