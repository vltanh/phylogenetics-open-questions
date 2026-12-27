module

public import CalibratedDates.Core

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace CalibratedDates

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {Ω I A J : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {w : I → ℝ} {Y : I → Ω → A} {S : A → A} {f : J → A → ℝ}
variable {μ : (A → ℝ) → ℝ} {ρ : ℝ}

def score (S : A → A) (f : J → A → ℝ) (j : J × Bool) : A → ℝ :=
  if j.2 then f j.1 ∘ S else f j.1

def ideal (μ : (A → ℝ) → ℝ) (f : J → A → ℝ) (j : J) : ℝ := μ (f j)

def mean (ρ : ℝ) (S : A → A) (μ : (A → ℝ) → ℝ) (f : J → A → ℝ) (j : J × Bool) : ℝ :=
  observed ρ S μ (score S f j)

def scale (w : I → ℝ) := ∑ i, (w i)^2

def estimate (w : I → ℝ) (Y : I → Ω → A) (S : A → A) (f : J → A → ℝ)
    (z : Ω) (j : J × Bool) := ∑ i, w i * score S f j (Y i z)

def Fits (M : J × Bool → ℝ) (r σ : ℝ) (m : J → ℝ) : Prop :=
  ∀ j, |M (j,false) - σ * M (j,true) - (1-σ) * m j| ≤ 2*r

def Accurate (M F : J × Bool → ℝ) (r : ℝ) : Prop :=
  ∀ j, |M j - F j| ≤ r

def risk (J : Type*) [Fintype J] (w : I → ℝ) (r : ℝ) : ℝ :=
  4 * Fintype.card J * Real.exp (-2*r^2 / scale w)

def radius (J : Type*) [Fintype J] (w : I → ℝ) (α : ℝ) : ℝ :=
  Real.sqrt (scale w / 2 * Real.log (4 * Fintype.card J / α))

def shrinking (w : I → ℝ) : ℝ := Real.sqrt (Real.sqrt (scale w))

structure Sampling (P : Measure Ω) (w : I → ℝ) (Y : I → Ω → A) (S : A → A)
    (f : J → A → ℝ) (μ : (A → ℝ) → ℝ) (ρ : ℝ) : Prop where
  rate : ErrorRate ρ
  valid : Valid μ
  test : ∀ j, InRange (f j)
  nonneg : ∀ i, 0 ≤ w i
  unit : ∑ i, w i = 1
  measured : ∀ i j, Measurable (fun z => score S f j (Y i z))
  independent : ∀ j, iIndepFun (fun i z => score S f j (Y i z)) P
  law : ∀ i j, (∫ z, score S f j (Y i z) ∂P) = mean ρ S μ f j

/-- The common bound applies to every fit, regardless of the number of candidates. -/
def Enclosure (M : J × Bool → ℝ) (r ρ : ℝ) (m : J → ℝ) (z : J) (b : ℝ) : Prop :=
  Fits M r ρ m ∧
  ∀ σ m', ErrorRate σ → InRange m' → m' z = 0 → Fits M r σ m' →
    |σ-ρ| * b ≤ 4*r ∧ ∀ j, (1-ρ)*b*|m' j-m j| ≤ 4*r*(1+b)

def Localized (M : J × Bool → ℝ) (r ρ : ℝ) (m : J → ℝ) (z : J) (δ : ℝ) : Prop :=
  Fits M r ρ m ∧
  ∀ σ m', ErrorRate σ → InRange m' → m' z = 0 → Fits M r σ m' →
    |σ-ρ| < δ ∧ ∀ j, |m' j-m j| < δ

end CalibratedDates
