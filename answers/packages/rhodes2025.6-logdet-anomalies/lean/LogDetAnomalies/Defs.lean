module

public import Mathlib

@[expose] public section

/-! Definitions shared verbatim with the independent Palomar challenge. -/
noncomputable section
open MeasureTheory

namespace LogDetAnomalies

/-- Backward-time ages, all measured in a single clock. -/
structure Clock where
  tau : ℝ
  hybrid : ℝ
  donor : ℝ
  root : ℝ
  tau_pos : 0 < tau
  tau_hybrid : tau < hybrid
  hybrid_donor : hybrid < donor
  donor_root : donor < root

structure Rates where
  stem : ℝ
  donor : ℝ
  native : ℝ
  shared : ℝ
  ancestral : ℝ
  stem_pos : 0 < stem
  donor_pos : 0 < donor
  native_pos : 0 < native
  shared_pos : 0 < shared
  ancestral_pos : 0 < ancestral

def survival (k a b : ℝ) : ℝ := Real.exp (-k * (b - a))

/-- Density of the first pair merger in a constant-rate population entered at age a. -/
def hazardDensity (k a t : ℝ) : ℝ := k * Real.exp (-k * (t - a))

/-- The discounted first-merger mass in a bounded population edge. -/
def early (s k a b : ℝ) : ℝ :=
  ∫ t in a..b, Real.exp (-s * t) * hazardDensity k a t

/-- First-merger recursion, with the older population already summarized by tail. -/
def stage (s k a b tail : ℝ) : ℝ := early s k a b + survival k a b * tail

def rootTransform (s k age : ℝ) : ℝ :=
  Real.exp (-s * age) * (k / (k + s))

structure Coefficients where
  B : ℝ
  v : ℝ
  D : ℝ
  N : ℝ
  C : ℝ
  O : ℝ

def coefficients (c : Clock) (r : Rates) (s : ℝ) : Coefficients :=
  let O := rootTransform s r.ancestral c.root
  let C := stage s r.shared c.donor c.root O
  { B := early s r.stem c.tau c.hybrid
    v := survival r.stem c.tau c.hybrid
    D := stage s r.donor c.hybrid c.donor C
    N := stage s r.native c.hybrid c.root O
    C := C
    O := O }

def branchBudget (c : Clock) (r : Rates) : ℝ :=
  r.stem * (c.hybrid - c.tau) + r.native * (c.root - c.hybrid) +
    r.donor * (c.donor - c.hybrid)

def totalLowDuration (c : Clock) : ℝ :=
  (c.hybrid - c.tau) + (c.root - c.hybrid) + (c.donor - c.hybrid)

def lowRates (low shared ancestral : ℝ)
    (hl : 0 < low) (hs : 0 < shared) (ha : 0 < ancestral) : Rates :=
  { stem := low, donor := low, native := low, shared := shared, ancestral := ancestral
    stem_pos := hl, donor_pos := hl, native_pos := hl, shared_pos := hs, ancestral_pos := ha }

def endpoint0 (p : Coefficients) : ℝ := p.B + p.v * p.N - p.O
def endpoint1 (p : Coefficients) : ℝ := p.B + p.v * p.D - p.C
def curvature (p : Coefficients) : ℝ := p.v * (p.D + p.N - 2 * p.O)

/-- Probability of either one of the two discordant parental routings. -/
def discordantRouting (q alpha : ℝ) : ℝ := (1 - alpha) * q * (1 - q)

def sisterTransform (p : Coefficients) (q alpha : ℝ) : ℝ :=
  let z := discordantRouting q alpha
  p.B + p.v * ((q - z) * p.D + (1 - q - z) * p.N + 2 * z * p.O)

def crossTransform (p : Coefficients) (q : ℝ) : ℝ := q * p.C + (1 - q) * p.O

/-- The JC distance equals population logDet with four equally frequent states. -/
def jcDistance (x : ℝ) : ℝ := -(3 / 4 : ℝ) * Real.log x

def jcMatrix (x : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => if i = j then (1 + 3 * x) / 16 else (1 - x) / 16

def populationLogDet (x : ℝ) : ℝ :=
  -(1 / 4 : ℝ) * (Real.log (Matrix.det (jcMatrix x)) - Real.log (1 / 256 : ℝ))

def contrast (e0 e1 h q : ℝ) : ℝ :=
  (1 - q) * e0 + q * e1 - h * q * (1 - q)

def threshold (e0 e1 : ℝ) : ℝ := (Real.sqrt e0 + Real.sqrt e1) ^ 2
def discriminant (e0 e1 h : ℝ) : ℝ := (h - e0 - e1) ^ 2 - 4 * e0 * e1
def lowerRoot (e0 e1 h : ℝ) : ℝ :=
  (h + e0 - e1 - Real.sqrt (discriminant e0 e1 h)) / (2 * h)
def upperRoot (e0 e1 h : ℝ) : ℝ :=
  (h + e0 - e1 + Real.sqrt (discriminant e0 e1 h)) / (2 * h)
def criticalCorrelation (e0 e1 k : ℝ) : ℝ := 1 - threshold e0 e1 / k

/-- Literal network vertices: 0=a, 1=b, 2=c, 3=cherry, 4=hybrid, 5=donor, 6=root. -/
def networkEdges : Finset (Fin 7 × Fin 7) :=
  {(6,5), (6,4), (5,2), (5,4), (4,3), (3,0), (3,1)}

def switchedParent (viaDonor : Bool) (x : Fin 7) : Fin 7 :=
  if x = 0 ∨ x = 1 then 3 else if x = 2 then 5 else if x = 3 then 4
  else if x = 4 then (if viaDonor then 5 else 6) else 6

def ancestor (viaDonor : Bool) (x y : Fin 7) : Prop :=
  ∃ n : Fin 7, ((switchedParent viaDonor)^[n.val]) y = x

def displaysPair (a b c : Fin 7) : Prop :=
  ∃ route : Bool, ∃ v : Fin 7,
    ancestor route v a ∧ ancestor route v b ∧ ¬ancestor route v c

end LogDetAnomalies
