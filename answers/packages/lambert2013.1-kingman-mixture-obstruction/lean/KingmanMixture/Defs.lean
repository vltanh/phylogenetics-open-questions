import Mathlib

/-! Definitions for the Kingman node-age moment obstruction.
No distributional conclusion is included in these definitions. -/

namespace KingmanMixture

open MeasureTheory

/-- Sum of the entries of a finite age list. -/
def ageSum : List ℝ → ℝ
  | [] => 0
  | x :: xs => x + ageSum xs

/-- Sum of the squared entries of a finite age list. -/
def ageSquareSum : List ℝ → ℝ
  | [] => 0
  | x :: xs => x ^ 2 + ageSquareSum xs

/-- Insert the youngest node after adding the same waiting time to every older node. -/
def insertShift (z : ℝ) (xs : List ℝ) : List ℝ := z :: xs.map (fun x => x + z)

/-- At stage k there are k+1 internal node ages, corresponding to k+2 tips.
W 0 is the last, two-lineage waiting time; W (k+1) is the new youngest gap. -/
def nodeAges {Ω : Type*} (W : ℕ → Ω → ℝ) : ℕ → Ω → List ℝ
  | 0, ω => [W 0 ω]
  | k + 1, ω => insertShift (W (k + 1) ω) (nodeAges W k ω)

def totalAge {Ω : Type*} (W : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ageSum (nodeAges W k ω)

def squaredAgeSum {Ω : Type*} (W : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ageSquareSum (nodeAges W k ω)

/-- Mean of a uniformly chosen node, conditional on the age list. -/
noncomputable def meanStatistic {Ω : Type*} (W : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  totalAge W k ω / ((k : ℝ) + 1)

/-- Product mean of two distinct uniformly chosen nodes. Only used at k ≥ 1. -/
noncomputable def pairStatistic {Ω : Type*} (W : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ((totalAge W k ω) ^ 2 - squaredAgeSum W k ω) / (((k : ℝ) + 1) * k)

/-- The mean waiting time with k+3 lineages: 1 / choose(k+3,2). -/
noncomputable def gapMean (k : ℕ) : ℝ := 2 / (((k : ℝ) + 2) * ((k : ℝ) + 3))

structure RawMoments where
  total : ℝ
  totalSq : ℝ
  squareSum : ℝ

/-- Deterministic moment update: m is the new number of nodes; e is the mean gap.
The gap has second moment 2 e² and its product moment with the old total factors. -/
def extendRaw (m e : ℝ) (r : RawMoments) : RawMoments where
  total := r.total + m * e
  totalSq := r.totalSq + 2 * m * e * r.total + 2 * m ^ 2 * e ^ 2
  squareSum := r.squareSum + 2 * e * r.total + 2 * m * e ^ 2

noncomputable def kingmanRaw : ℕ → RawMoments
  | 0 => ⟨1, 2, 2⟩
  | k + 1 => extendRaw ((k : ℝ) + 2) (gapMean k) (kingmanRaw k)

/-- Recurrences for the one-node mean and two-distinct-node product moment.
The pair value at stage zero is a convention, multiplied by zero in the first update. -/
noncomputable def nodeMean : ℕ → ℝ
  | 0 => 1
  | k + 1 => gapMean k + ((k : ℝ) + 1) / ((k : ℝ) + 2) * nodeMean k

noncomputable def nodePair : ℕ → ℝ
  | 0 => 1
  | k + 1 => 2 * (gapMean k) ^ 2 +
      2 * gapMean k * ((k : ℝ) + 1) / ((k : ℝ) + 2) * nodeMean k +
      (k : ℝ) / ((k : ℝ) + 2) * nodePair k

noncomputable def nodeCov (k : ℕ) : ℝ := nodePair k - (nodeMean k) ^ 2

/-- Explicit first-two-moment conditions, all satisfied by independent exponential gaps
with rates choose(j+2,2). The integrability requirements permit every integral operation
used below. They do not assert a covariance sign or a mixture obstruction. -/
structure WaitingMomentConditions {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : ℕ → Ω → ℝ) : Prop where
  total_integrable : ∀ k, Integrable (totalAge W k) μ
  totalSq_integrable : ∀ k, Integrable (fun ω => (totalAge W k ω) ^ 2) μ
  squareSum_integrable : ∀ k, Integrable (squaredAgeSum W k) μ
  wait_integrable : ∀ k, Integrable (W k) μ
  waitSq_integrable : ∀ k, Integrable (fun ω => (W k ω) ^ 2) μ
  cross_integrable : ∀ k, Integrable (fun ω => W (k + 1) ω * totalAge W k ω) μ
  initial_mean : (∫ ω, W 0 ω ∂μ) = 1
  initial_second : (∫ ω, (W 0 ω) ^ 2 ∂μ) = 2
  wait_mean : ∀ k, (∫ ω, W (k + 1) ω ∂μ) = gapMean k
  wait_second : ∀ k, (∫ ω, (W (k + 1) ω) ^ 2 ∂μ) = 2 * (gapMean k) ^ 2
  cross_moment : ∀ k, (∫ ω, W (k + 1) ω * totalAge W k ω ∂μ) =
    gapMean k * (∫ ω, totalAge W k ω ∂μ)

/-- Kingman's pair-merger rate with j+2 lineages. -/
noncomputable def kingmanRate (j : ℕ) : ℝ := (((j : ℝ) + 2) * ((j : ℝ) + 1)) / 2

end KingmanMixture
