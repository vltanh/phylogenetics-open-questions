import Mathlib

noncomputable section

open scoped BigOperators

namespace FossilClock

inductive Report where
  | none
  | oldestCell (low high : ℝ)

structure Survey where
  relative : ℝ
  boundary : ℝ
  rate : ℝ
  report : Report

def Survey.Valid (s : Survey) : Prop :=
  0 < s.relative ∧ 0 < s.rate ∧ 0 ≤ s.boundary ∧
    match s.report with
    | .none => True
    | .oldestCell low high => s.boundary ≤ low ∧ low < high

def Survey.hasFind (s : Survey) : Prop :=
  ∃ low high, s.report = .oldestCell low high

def age (s : Survey) (scale : ℝ) : ℝ :=
  s.relative * scale

def oldestMass (rate t low high : ℝ) : ℝ :=
  if t ≤ low then 0
  else Real.exp (-(rate * max (t - high) 0)) *
    (1 - Real.exp (-(rate * (min t high - low))))

def reportMass (s : Survey) (scale : ℝ) : ℝ :=
  let t := age s scale
  match s.report with
  | .none => Real.exp (-(s.rate * max (t - s.boundary) 0))
  | .oldestCell low high => oldestMass s.rate t low high

def likelihood {k : ℕ} (s : Fin k → Survey) (scale : ℝ) : ℝ :=
  ∏ i, reportMass (s i) scale

def upperAge (s : Survey) : ℝ :=
  match s.report with
  | .none => s.boundary
  | .oldestCell _ high => high

def lowerAge (s : Survey) : ℝ :=
  match s.report with
  | .none => 0
  | .oldestCell low _ => low

def deficit (s : Survey) (scale : ℝ) : ℝ :=
  s.rate * max (age s scale - upperAge s) 0

def deficitSum {k : ℕ} (s : Fin k → Survey) (scale : ℝ) : ℝ :=
  ∑ i, deficit (s i) scale

def Compatible (s : Survey) (scale wait : ℝ) : Prop :=
  match s.report with
  | .none => max (age s scale - s.boundary) 0 ≤ wait
  | .oldestCell low high => low ≤ age s scale - wait ∧ age s scale - wait ≤ high

def Accepted {k : ℕ} (s : Fin k → Survey) (scale cutoff : ℝ) : Prop :=
  (∀ i, lowerAge (s i) ≤ age (s i) scale) ∧ deficitSum s scale ≤ cutoff

def conditionedScore (s : Survey) (scale : ℝ) : ℝ :=
  Real.log (reportMass s scale) -
    Real.log (1 - Real.exp (-(s.rate * (age s scale - s.boundary))))

def boundaryScore (s : Survey) (scale : ℝ) : ℝ :=
  match s.report with
  | .none => 0
  | .oldestCell low high =>
    let t := age s scale
    let c := s.rate * s.relative
    let unconditioned := if t < high then c / (Real.exp (s.rate * (t - low)) - 1) else -c
    unconditioned - c / (Real.exp (s.rate * (t - s.boundary)) - 1)

end FossilClock
