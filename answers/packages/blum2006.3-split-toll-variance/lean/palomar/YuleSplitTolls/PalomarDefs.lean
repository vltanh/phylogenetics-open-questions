import Mathlib

open scoped BigOperators
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace YuleSplitTollsChallenge

noncomputable section

inductive PlaneTree where
  | leaf
  | fork (left right : PlaneTree)
  deriving DecidableEq

namespace PlaneTree

def leaves : PlaneTree → ℕ
  | .leaf => 1
  | .fork left right => leaves left + leaves right

def height : PlaneTree → ℕ
  | .leaf => 0
  | .fork left right => 1 + max (height left) (height right)

def probability : PlaneTree → ℝ
  | .leaf => 1
  | .fork left right =>
    probability left * probability right / (((leaves left + leaves right : ℕ) : ℝ) - 1)

def shapesAux : ℕ → ℕ → List PlaneTree
  | 0, _ => []
  | _ + 1, 0 => []
  | _ + 1, 1 => [.leaf]
  | fuel + 1, n + 2 =>
    (List.range (n + 1)).flatMap fun k =>
      (shapesAux fuel (k + 1)).flatMap fun left =>
        (shapesAux fuel (n + 1 - k)).map fun right => .fork left right

def shapes (n : ℕ) : List PlaneTree := shapesAux n n

def addToll (b : PlaneTree → ℝ) : PlaneTree → ℝ
  | .leaf => b .leaf
  | .fork left right => b (.fork left right) + addToll b left + addToll b right

end PlaneTree

def expectation (n : ℕ) (f : PlaneTree → ℝ) : ℝ :=
  ((PlaneTree.shapes n).map fun t => t.probability * f t).sum


def stat (h : ℕ → ℕ → ℝ) : PlaneTree → ℝ :=
  PlaneTree.addToll (fun t =>
    match t with
    | .leaf => 0
    | .fork left right => h left.leaves right.leaves)

def mean (h : ℕ → ℕ → ℝ) (n : ℕ) : ℝ := expectation n (stat h)

def variance (h : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  expectation n (fun t => (stat h t - mean h n)^2)

def splitMean (h : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.Ico 1 n, h i (n - i)) / ((n : ℝ) - 1)

def centeredToll (h : ℕ → ℕ → ℝ) (n i : ℕ) : ℝ :=
  h i (n - i) + mean h i + mean h (n - i) - mean h n

def splitInnovation (h : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.Ico 1 n, (centeredToll h n i)^2) / ((n : ℝ) - 1)

def transfer (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  f n + 2 * n * ∑ k ∈ Finset.Ico 2 n, f k / ((k : ℝ) * (k + 1))

inductive Family where
  | edge
  | quarter
  deriving DecidableEq

def eventCut (f : Family) (n : ℕ) : ℕ :=
  match f with
  | .edge => 1
  | .quarter => n / 4

def splitChance (f : Family) (n : ℕ) : ℝ :=
  2 * (eventCut f n : ℝ) / ((n : ℝ) - 1)

def familyToll (f : Family) (β : ℝ) (i j : ℕ) : ℝ :=
  let n := i + j
  let p := splitChance f n
  if n < 4 then 0 else
    Real.rpow n β * ((if min i j ≤ eventCut f n then 1 else 0) - p) /
      Real.sqrt (p * (1 - p))

def commonVariance (β : ℝ) (n : ℕ) : ℝ :=
  transfer (fun k => if 4 ≤ k then Real.rpow k (2 * β) else 0) n

def cutoffToll (K i j : ℕ) : ℝ :=
  if 4 ≤ i + j ∧ i + j ≤ K then (i + j : ℕ) else 0

def boundedContinuous (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ ∃ C : ℝ, ∀ x, |f x| ≤ C

def gaussianLimit (f : Family) (β : ℝ) (σ : NNReal) : Prop :=
  ∀ test : ℝ → ℝ, boundedContinuous test →
    Tendsto (fun n : ℕ => expectation n (fun t =>
      test (stat (familyToll f β) t / Real.sqrt (commonVariance β n))))
      atTop (𝓝 (∫ x, test x ∂(gaussianReal 0 σ)))

def powerScaledLaw (f : Family) (β : ℝ) (n : ℕ) : Measure ℝ :=
  ((PlaneTree.shapes n).map fun t =>
    ENNReal.ofReal t.probability •
      Measure.dirac (stat (familyToll f β) t / Real.rpow n β)).sum

def quadraticTransportSquared (μ ν : Measure ℝ) : ℝ :=
  sInf {cost : ℝ | ∃ π : Measure (ℝ × ℝ),
    IsProbabilityMeasure π ∧ Measure.map Prod.fst π = μ ∧ Measure.map Prod.snd π = ν ∧
    cost = ∫ xy, (xy.1 - xy.2)^2 ∂π}

def squareIntegrableCentered (ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ Integrable (fun x : ℝ => x^2) ν ∧
    (∫ x, x ∂ν) = 0

def quarterFixedPoint (β : ℝ) (ν : Measure ℝ) : Prop :=
  let uniform : Measure ℝ := volume.restrict (Set.Icc 0 1)
  ν = Measure.map (fun w : (ℝ × ℝ) × ℝ =>
    let u := w.2
    Real.rpow u β * w.1.1 + Real.rpow (1 - u) β * w.1.2 +
      if u ≤ 1/4 ∨ 3/4 ≤ u then 1 else -1) ((ν.prod ν).prod uniform)

end
end YuleSplitTollsChallenge
