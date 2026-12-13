import Mathlib

open scoped Classical

namespace OperatorFlow

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

abbrev TaxonPair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev DistanceVector (n : ℕ) := TaxonPair n → ℝ
abbrev Mask (n : ℕ) := Fin n → Bool

def shares {n : ℕ} (e f : TaxonPair n) : Prop :=
  e.1.1 = f.1.1 ∨ e.1.1 = f.1.2 ∨ e.1.2 = f.1.1 ∨ e.1.2 = f.1.2

def maskMass {n : ℕ} (r : Mask n) : ℝ :=
  1 / (↑((n + 1) * n.choose (Finset.univ.filter (fun i => r i = true)).card) : ℝ)

def maskLaw (n : ℕ) : Measure (Mask n) :=
  ∑ r : Mask n, ENNReal.ofReal (maskMass r) • Measure.dirac r

def noiseLaw (n : ℕ) : Measure (DistanceVector n) :=
  volume.restrict (Icc (fun _ => 0) (fun _ => 1))

def width (α : ℝ) : ℝ := 1 + 2 * α

def coefficient {n : ℕ} (α : ℝ) (r : Mask n) (u : DistanceVector n) (e : TaxonPair n) : ℝ :=
  if r e.1.1 = r e.1.2 then
    if r e.1.1 then 1 else -1
  else width α * (2 * u e - 1)

def child {n : ℕ} (α : ℝ) (r : Mask n) (x y u : DistanceVector n) : DistanceVector n :=
  fun e => (x e + y e) / 2 + coefficient α r u e * ((x e - y e) / 2)

def coeffMoment {n : ℕ} (α : ℝ) (e f : TaxonPair n) : ℝ :=
  if e = f then (6 + width α ^ 2) / 9
  else if shares e f then 1 / 2 else 1 / 3

def crossLaw {n : ℕ} (α : ℝ) (μ : Measure (DistanceVector n)) : Measure (DistanceVector n) :=
  Measure.map
    (fun s : (DistanceVector n × DistanceVector n) × (Mask n × DistanceVector n) =>
      child α s.2.1 s.1.1 s.1.2 s.2.2)
    ((μ.prod μ).prod ((maskLaw n).prod (noiseLaw n)))

def finiteSecond {n : ℕ} (μ : Measure (DistanceVector n)) : Prop :=
  ∀ e : TaxonPair n, Integrable (fun d : DistanceVector n => (d e) ^ 2) μ

def mean {n : ℕ} (μ : Measure (DistanceVector n)) (e : TaxonPair n) : ℝ :=
  ∫ d : DistanceVector n, d e ∂μ

def cov {n : ℕ} (μ : Measure (DistanceVector n)) (e f : TaxonPair n) : ℝ :=
  ∫ d : DistanceVector n, (d e - mean μ e) * (d f - mean μ f) ∂μ

def distSq {n : ℕ} (x y : DistanceVector n) : ℝ :=
  ∑ e : TaxonPair n, (x e - y e) ^ 2

def dispersion {n m : ℕ} (population : Fin m × Bool → DistanceVector n) : ℝ :=
  (∑ i : Fin m × Bool, ∑ j : Fin m × Bool, distSq (population i) (population j)) / 2

abbrev PairDraw (n : ℕ) := Mask n × (DistanceVector n × DistanceVector n)

def drawLaw (n m : ℕ) : Measure (Fin m → PairDraw n) :=
  Measure.pi (fun _ : Fin m => (maskLaw n).prod ((noiseLaw n).prod (noiseLaw n)))

def sweep {n m : ℕ} (population : Fin m × Bool → DistanceVector n)
    (sample : Fin m → PairDraw n) (i : Fin m × Bool) : DistanceVector n :=
  let draw := sample i.1
  let x := population (i.1, false)
  let y := population (i.1, true)
  if i.2 then child 1 (fun t => !(draw.1 t)) x y draw.2.2
  else child 1 draw.1 x y draw.2.1

def entry {n : ℕ} (d : DistanceVector n) (i j : Fin n) : ℝ :=
  if h : i < j then d ⟨(i, j), h⟩
  else if h : j < i then d ⟨(j, i), h⟩ else 0

def pairs (j : Fin 3) : Fin 4 × Fin 4 :=
  if j = 0 then (0, 1) else if j = 1 then (0, 2) else (0, 3)

def splitScore (d : DistanceVector 4) (j : Fin 3) : ℝ :=
  if j = 0 then entry d 0 1 + entry d 2 3
  else if j = 1 then entry d 0 2 + entry d 1 3
  else entry d 0 3 + entry d 1 2

def quartetQ (d : DistanceVector 4) (i j : Fin 4) : ℝ :=
  2 * entry d i j - (∑ k : Fin 4, entry d i k) - (∑ k : Fin 4, entry d j k)

def firstMin (v : Fin 3 → ℝ) : Fin 3 :=
  if v 0 ≤ v 1 ∧ v 0 ≤ v 2 then 0 else if v 1 ≤ v 2 then 1 else 2

def quartet (d : DistanceVector 4) : Fin 3 :=
  firstMin (splitScore d)

def maskChildLaw (α : ℝ) (r : Mask 4) (x y : DistanceVector 4) : Measure (DistanceVector 4) :=
  Measure.map (child α r x y) (noiseLaw 4)

def scoreLaw (α : ℝ) (r : Mask 4) (x y : DistanceVector 4) (j : Fin 3) : Measure ℝ :=
  Measure.map (fun d => splitScore d j) (maskChildLaw α r x y)

def survival (ν : Measure ℝ) (strict : Bool) (z : ℝ) : ℝ :=
  if strict then (ν (Ioi z)).toReal else (ν (Ici z)).toReal

def conditionalSplit (α : ℝ) (r : Mask 4) (x y : DistanceVector 4) (j : Fin 3) : ℝ :=
  ((maskChildLaw α r x y) {d | quartet d = j}).toReal

def transition (α : ℝ) (x y : DistanceVector 4) (j : Fin 3) : ℝ :=
  ∑ r : Mask 4, maskMass r * conditionalSplit α r x y j

def fromEntries (d : Fin 6 → ℝ) (e : TaxonPair 4) : ℝ :=
  if e.1 = (0, 1) then d 0
  else if e.1 = (0, 2) then d 1
  else if e.1 = (0, 3) then d 2
  else if e.1 = (1, 2) then d 3
  else if e.1 = (1, 3) then d 4
  else d 5

def decreasingFirst : DistanceVector 4 := fromEntries ![19, 20, 24, 20, 20, 20]
def decreasingSecond : DistanceVector 4 := fromEntries ![23, 20, 24, 20, 20, 20]
def increasingFirst : DistanceVector 4 := fromEntries ![20, 21, 21, 21, 21, 20]
def increasingSecond : DistanceVector 4 := fromEntries ![21, 22, 22, 21, 21, 20]

end
end OperatorFlow


open MeasureTheory
open scoped BigOperators

namespace OperatorFlowChallenge

open OperatorFlow

theorem coefficient_moments {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (e f : TaxonPair n) :
    (∫ s : Mask n × DistanceVector n, coefficient α s.1 s.2 e ∂((maskLaw n).prod (noiseLaw n))) = 0 ∧
    (∫ s : Mask n × DistanceVector n, coefficient α s.1 s.2 e * coefficient α s.1 s.2 f
      ∂((maskLaw n).prod (noiseLaw n))) = coeffMoment α e f := by
  sorry

theorem neutral_moments {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (μ : Measure (DistanceVector n))
    [IsProbabilityMeasure μ] (hμ : finiteSecond μ) :
    finiteSecond (crossLaw α μ) ∧
    (∀ e, mean (crossLaw α μ) e = mean μ e) ∧
    (∀ e f, cov (crossLaw α μ) e f = (1 + coeffMoment α e f) / 2 * cov μ e f) := by
  sorry

theorem stationary_iff_point {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (hcrit : width α ^ 2 ≠ 3)
    (μ : Measure (DistanceVector n)) [IsProbabilityMeasure μ] (hμ : finiteSecond μ) :
    crossLaw α μ = μ ↔ ∃ d : DistanceVector n, μ = Measure.dirac d := by
  sorry

theorem independent_sweep {n m : ℕ} (population : Fin m × Bool → DistanceVector n) :
    (∫ s : Fin m → PairDraw n, dispersion (sweep population s) ∂(drawLaw n m)) -
      dispersion population =
      (2 * (m : ℝ) / 3 - 1 / 2) *
        ∑ i : Fin m, distSq (population (i, false)) (population (i, true)) := by
  sorry

theorem quartet_score_rule (d : DistanceVector 4) :
    firstMin (fun j => quartetQ d (pairs j).1 (pairs j).2) = quartet d := by
  sorry

theorem quartet_survival_integral {α : ℝ} (hα : 0 ≤ α) (r : Mask 4)
    (x y : DistanceVector 4) (j : Fin 3) :
    conditionalSplit α r x y j =
      ∫ z : ℝ, (∏ i : Fin 3, if i = j then 1 else
        survival (scoreLaw α r x y i) (decide (i < j)) z) ∂(scoreLaw α r x y j) := by
  sorry

theorem decreasing_example :
    quartet decreasingFirst = 0 ∧ quartet decreasingSecond = 1 ∧
    transition 1 decreasingFirst decreasingSecond = ![17 / 36, 19 / 36, 0] := by
  sorry

theorem increasing_example :
    quartet increasingFirst = 0 ∧ quartet increasingSecond = 0 ∧
    transition 1 increasingFirst increasingSecond = ![398 / 405, 7 / 810, 7 / 810] := by
  sorry

end OperatorFlowChallenge
