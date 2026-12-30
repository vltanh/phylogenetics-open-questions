module

public import Mathlib

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator
namespace ReversibleTimes

def pairMode (decay θ t : ℝ) : ℝ := Real.exp (-2 * decay * t) / (1 + θ * decay)

def coalescentRate (θ : ℝ) : ℝ := 2 / θ

/-- An exponential waiting-time density integrated against a decay mode. -/
def tailTransform (c k : ℝ) : ℝ :=
  ∫ x : ℝ in Ioi 0, c * Real.exp (-c * x) * Real.exp (-k * x)

def finiteTransform (c k d : ℝ) : ℝ :=
  ∫ x : ℝ in 0..d, c * Real.exp (-c * x) * Real.exp (-k * x)

/-- Exact pair history, with its exponential coalescent delay retained. -/
def pairHistory (decay θ t : ℝ) : ℝ :=
  Real.exp (-2 * decay * t) * tailTransform (coalescentRate θ) (2 * decay)

/-- The sister pair coalesces before entering the root population. -/
def earlyHistory (decay θ t₁ t₂ : ℝ) : ℝ :=
  Real.exp (-decay * (t₁ + 2 * t₂)) *
    finiteTransform (coalescentRate θ) decay (t₂ - t₁) *
    tailTransform (coalescentRate θ) (2 * decay)

/-- No earlier coalescence; all three equally likely root histories have the same contrast. -/
def lateHistory (decay θ t₁ t₂ : ℝ) : ℝ :=
  Real.exp (-coalescentRate θ * (t₂ - t₁)) * Real.exp (-3 * decay * t₂) *
    tailTransform (3 * coalescentRate θ) (3 * decay) *
    tailTransform (coalescentRate θ) (2 * decay)

def tripleHistory (decay θ t₁ t₂ : ℝ) : ℝ :=
  earlyHistory decay θ t₁ t₂ + lateHistory decay θ t₁ t₂

def tripleMode (decay θ t₁ t₂ : ℝ) : ℝ :=
  Real.exp (-decay * (t₁ + 2 * t₂)) / ((1 + θ * decay / 2) * (1 + θ * decay))

def spectralContrast (a b θ : ℝ) : ℝ :=
  (b / a) * Real.log (1 + a * θ) - Real.log (1 + b * θ)

def recoverTime (decay θ d : ℝ) : ℝ :=
  -(Real.log d + Real.log (1 + θ * decay)) / (2 * decay)

def populationOffset (decay θ : ℝ) : ℝ := Real.log (1 + θ * decay) / (2 * decay)

def f81Ratio (z : ℝ) : ℝ := (2 + z)^2 / (4 * (1 + z))

def recoverScaledPopulation (R : ℝ) : ℝ :=
  2 * (R - 1 + Real.sqrt (R * (R - 1)))

def tripleRatio (x y m : ℝ) : ℝ := x * y^2 / m^2

def mean {κ : Type*} [Fintype κ] (π f : κ → ℝ) : ℝ := ∑ i, π i * f i

def f81Transition {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π : κ → ℝ) (decay t : ℝ) (i j : κ) : ℝ :=
  π j + Real.exp (-decay * t) * ((if i = j then 1 else 0) - π j)

def transport {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π : κ → ℝ) (decay t : ℝ) (f : κ → ℝ) (i : κ) : ℝ :=
  ∑ j, f81Transition π decay t i j * f j

/-- The ordinary pruning expectation of one centered contrast at three gene-tree tips. -/
def geneTriple {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π f : κ → ℝ) (decay T₁ T₂ : ℝ) : ℝ :=
  mean π (fun r =>
    transport π decay (T₂ - T₁) (fun s => (transport π decay T₁ f s)^2) r *
    transport π decay T₂ f r)

def pairObservation {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π f : κ → ℝ) (decay θ t : ℝ) : ℝ :=
  ∫ x : ℝ in Ioi 0,
    coalescentRate θ * Real.exp (-coalescentRate θ * x) *
      mean π (fun r => (transport π decay (t + x) f r)^2)

/-- The early and late finite-coalescent-history expectations of actual pruning values. -/
def earlyObservation {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π f : κ → ℝ) (decay θ t₁ t₂ : ℝ) : ℝ :=
  ∫ x : ℝ in 0..(t₂ - t₁),
    coalescentRate θ * Real.exp (-coalescentRate θ * x) *
      (∫ y : ℝ in Ioi 0,
        coalescentRate θ * Real.exp (-coalescentRate θ * y) *
          geneTriple π f decay (t₁ + x) (t₂ + y))

def lateObservation {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π f : κ → ℝ) (decay θ t₁ t₂ : ℝ) : ℝ :=
  Real.exp (-coalescentRate θ * (t₂ - t₁)) *
    (∫ x : ℝ in Ioi 0,
      (3 * coalescentRate θ) * Real.exp (-(3 * coalescentRate θ) * x) *
        (∫ y : ℝ in Ioi 0,
          coalescentRate θ * Real.exp (-coalescentRate θ * y) *
            geneTriple π f decay (t₂ + x) (t₂ + x + y)))

def tripleObservation {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π f : κ → ℝ) (decay θ t₁ t₂ : ℝ) : ℝ :=
  earlyObservation π f decay θ t₁ t₂ + lateObservation π f decay θ t₁ t₂

def indicatorContrast {κ : Type*} [DecidableEq κ] (π : κ → ℝ) (i j : κ) : ℝ :=
  (if j = i then 1 else 0) - π i

def pairOperator {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Matrix κ κ ℝ) (θ t : ℝ) : Matrix κ κ ℝ :=
  cfc (fun z : ℝ => Real.exp (2 * t * z) / (1 - θ * z)) S

/-- Integrate each reversible spectral mode over its actual coalescent waiting time. -/
def integratedPair {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Matrix κ κ ℝ) (θ t : ℝ) : Matrix κ κ ℝ :=
  cfc (fun z : ℝ => pairHistory (-z) θ t) S

def genePair {κ : Type*} [Fintype κ]
    (π : κ → ℝ) (K : Matrix κ κ ℝ) (i j : κ) : ℝ :=
  ∑ r, π r * K r i * K r j

/-- Joint site-pattern probabilities, before whitening, integrated over the MSC delay. -/
def observedPair {κ : Type*} [Fintype κ]
    (π : κ → ℝ) (K : ℝ → Matrix κ κ ℝ) (θ t : ℝ) (i j : κ) : ℝ :=
  ∫ x : ℝ in Ioi 0,
    coalescentRate θ * Real.exp (-coalescentRate θ * x) *
      genePair π (K (t + x)) i j

def whiten {κ : Type*} (π : κ → ℝ) (F : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  fun i j => F i j / (Real.sqrt (π i) * Real.sqrt (π j))

def symmetrize {κ : Type*} (π : κ → ℝ) (Q : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  fun i j => Real.sqrt (π i) * Q i j / Real.sqrt (π j)

def unsymmetrize {κ : Type*} (π : κ → ℝ) (S : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  fun i j => S i j * Real.sqrt (π j) / Real.sqrt (π i)

def weightedRate {κ : Type*} [Fintype κ]
    (π : κ → ℝ) (S : Matrix κ κ ℝ) : ℝ := -(∑ i, π i * S i i)

/-- Basis-independent reconstruction from two observed whitened pair matrices. -/
def recoverGenerator {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π : κ → ℝ) (A B : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  (weightedRate π (CFC.log B - CFC.log A))⁻¹ • (CFC.log B - CFC.log A)

end ReversibleTimes
