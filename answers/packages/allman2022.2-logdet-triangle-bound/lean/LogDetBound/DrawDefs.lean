module

public import LogDetBound.ClockDefs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
namespace LogDetBound

noncomputable section

open Matrix MeasureTheory
open scoped BigOperators

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

/-- A realization of the substitution class and possible coalescence times.
The common tail is the fallback time when an edge has no merger. -/
structure Draw (ι : Type*) [Fintype ι] where
  rate : Rate ι
  γ : ℝ
  probability : 0 ≤ γ
  complement : γ ≤ 1
  tail : ℝ
  shared : ℝ
  left : ℝ
  right : ℝ
  early : ℝ
  tail_pos : 0 < tail
  shared_pos : 0 < shared
  left_pos : 0 < left
  right_pos : 0 < right
  early_pos : 0 < early

def choice (γ : ℝ) (i : Bool) : ℝ := if i then γ else 1 - γ

def outgroupTime (d : Draw ι) (i : Bool) : ℝ :=
  if i then min d.shared d.tail else d.tail

def sisterTime (d : Draw ι) (i j : Bool) : ℝ :=
  min d.early (if i = j then
    if i then min d.right (outgroupTime d true) else min d.left d.tail
    else d.tail)

def sisterSite (d : Draw ι) : Mat ι :=
  ∑ i : Bool, ∑ j : Bool,
    (choice d.γ i * choice d.γ j) • pairSite d.rate (sisterTime d i j)

def crossSite (d : Draw ι) : Mat ι :=
  ∑ i : Bool, choice d.γ i • pairSite d.rate (outgroupTime d i)

def average (μ : Measure Ω) (F : Ω → Mat ι) : Mat ι :=
  Matrix.of fun i j => ∫ ω, F ω i j ∂μ

def marginal (μ : Measure Ω) (f : Ω → Draw ι) (i : ι) : ℝ :=
  ∫ ω, (f ω).rate.π i ∂μ

def sisters (μ : Measure Ω) (f : Ω → Draw ι) : Mat ι :=
  average μ (fun ω => sisterSite (f ω))

def outgroup (μ : Measure Ω) (f : Ω → Draw ι) : Mat ι :=
  average μ (fun ω => crossSite (f ω))

/-- Integrability of the conditional site probabilities in the mixture. -/
structure SiteIntegrable (μ : Measure Ω) (f : Ω → Draw ι) : Prop where
  one : ∀ i, Integrable (fun ω => (f ω).rate.π i) μ
  sister : ∀ i j, Integrable (fun ω => sisterSite (f ω) i j) μ
  cross : ∀ i j, Integrable (fun ω => crossSite (f ω) i j) μ

end

end LogDetBound
