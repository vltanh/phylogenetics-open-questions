import Mathlib

open scoped BigOperators
open MeasureTheory

namespace RandomDeepQuartet

noncomputable section

structure Environment (Ω : Type*) where
  offspring : List ℕ → Ω → ℕ
  affinity : List ℕ → ℕ → Ω → ℝ

def reproduction (e : Environment Ω) (v : List ℕ) (ω : Ω) : ℕ × (ℕ → ℝ) :=
  (e.offspring v ω, fun j => e.affinity v j ω)

def admissible [MeasurableSpace Ω] (μ : Measure Ω) (e : Environment Ω) : Prop :=
  (∀ v, Measurable (reproduction e v)) ∧
  (∀ v, Measure.map (reproduction e v) μ = Measure.map (reproduction e []) μ) ∧
  ProbabilityTheory.iIndepFun (reproduction e) μ ∧
  (∀ v ω j, j < e.offspring v ω → e.affinity v j ω ∈ Set.Ioc (0 : ℝ) 1) ∧
  Integrable (fun ω => (e.offspring [] ω : ℝ) ^ 2) μ

def generation (e : Environment Ω) : ℕ → List ℕ → Ω → ℕ
  | 0, _, _ => 1
  | h + 1, v, ω =>
    ∑ j ∈ Finset.range (e.offspring v ω), generation e h (v ++ [j]) ω

def weightSum (e : Environment Ω) : ℕ → List ℕ → Ω → ℝ
  | 0, _, _ => 1
  | h + 1, v, ω =>
    ∑ j ∈ Finset.range (e.offspring v ω),
      e.affinity v j ω * weightSum e h (v ++ [j]) ω

def sitePairSum (e : Environment Ω) : ℕ → List ℕ → Ω → ℝ
  | 0, _, _ => 1
  | h + 1, v, ω =>
    (∑ j ∈ Finset.range (e.offspring v ω), sitePairSum e h (v ++ [j]) ω) +
    ∑ j ∈ Finset.range (e.offspring v ω),
      ∑ l ∈ (Finset.range (e.offspring v ω)).erase j,
        (e.affinity v j ω * weightSum e h (v ++ [j]) ω) *
        (e.affinity v l ω * weightSum e h (v ++ [l]) ω)

def branchingMean [MeasurableSpace Ω] (μ : Measure Ω) (e : Environment Ω) : ℝ :=
  ∫ ω, (e.offspring [] ω : ℝ) ∂μ

def growth [MeasurableSpace Ω] (μ : Measure Ω) (e : Environment Ω) : ℝ :=
  ∫ ω, weightSum e 1 [] ω ∂μ

def cascadeRatio [MeasurableSpace Ω] (μ : Measure Ω) (e : Environment Ω) : ℝ :=
  (∫ ω, ∑ j ∈ Finset.range (e.offspring [] ω), e.affinity [] j ω ^ 2 ∂μ) /
    growth μ e ^ 2

def siteRatio [MeasurableSpace Ω] (μ : Measure Ω) (e : Environment Ω) : ℝ :=
  branchingMean μ e / growth μ e ^ 2

def crossTerm [MeasurableSpace Ω] (μ : Measure Ω) (e : Environment Ω) : ℝ :=
  (∫ ω, ∑ j ∈ Finset.range (e.offspring [] ω),
    ∑ l ∈ (Finset.range (e.offspring [] ω)).erase j,
      e.affinity [] j ω * e.affinity [] l ω ∂μ) / growth μ e ^ 2

def cascade [MeasurableSpace Ω] (μ : Measure Ω) (e : Environment Ω) (h : ℕ) (ω : Ω) : ℝ :=
  weightSum e h [] ω / growth μ e ^ h

def siteMoment [MeasurableSpace Ω] (μ : Measure Ω) (e : Environment Ω) (h : ℕ) : ℝ :=
  ∫ ω, sitePairSum e h [] ω / growth μ e ^ (2 * h) ∂μ

inductive Split where
  | ab_cd
  | ac_bd
  | ad_bc
  deriving DecidableEq, Fintype

def side : Split → Fin 4 → Bool
  | .ab_cd, i => i == 0 || i == 1
  | .ac_bd, i => i == 0 || i == 2
  | .ad_bc, i => i == 0 || i == 3

def pathLength (q : Split) (pendant : Fin 4 → ℝ) (t : ℝ) (i j : Fin 4) : ℝ :=
  if i = j then 0 else pendant i + pendant j + if side q i = side q j then 0 else t

abbrev PairEstimates := Fin 4 → Fin 4 → ℝ

def meanCorrelation (q : Split) (pendant w : Fin 4 → ℝ) («λ» t : ℝ) : PairEstimates :=
  fun i j => w i * w j * Real.exp (-«λ» * pathLength q pendant t i j)

def hammingSum {n : ℕ} (r k : ℕ) (cluster : Fin 4 → Finset (Fin n))
    (counts : Fin n → Fin n → ℕ) : PairEstimates :=
  fun i j => ∑ u ∈ cluster i, ∑ v ∈ cluster j,
    (1 - (r : ℝ) * counts u v / (((r : ℝ) - 1) * k))

def score (c : PairEstimates) : Split → ℝ
  | .ab_cd => c 0 1 * c 2 3
  | .ac_bd => c 0 2 * c 1 3
  | .ad_bc => c 0 3 * c 1 2

def chooseSplit (c : PairEstimates) : Split := by
  classical
  exact if score c .ac_bd ≤ score c .ab_cd ∧ score c .ad_bc ≤ score c .ab_cd then .ab_cd
    else if score c .ad_bc ≤ score c .ac_bd then .ac_bd else .ad_bc

def relativeTolerance («λ» f : ℝ) : ℝ := Real.tanh («λ» * f / 2) / 2

def totalVariation {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ :=
  (∑ x, |p x - q x|) / 2

def probabilityMass {X : Type*} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1)

end

end RandomDeepQuartet
