module

public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace CalibratedDates

def InRange {A : Type*} (f : A → ℝ) : Prop := ∀ a, f a ∈ Set.Icc 0 1

def ErrorRate (ρ : ℝ) : Prop := 0 < ρ ∧ ρ < 1

def weight (ρ : ℝ) (k : ℕ) : ℝ := (1-ρ) * ρ^k

def tilted (ρ : ℝ) (a : ℕ → ℝ) : ℝ := ∑' k, weight ρ k * a k

def partialSum (ρ : ℝ) (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ range m, weight ρ k * a k

/-- A bounded expectation operator on the latent genealogies. -/
def Valid {A : Type*} (μ : (A → ℝ) → ℝ) : Prop :=
  ∀ f, InRange f → μ f ∈ Set.Icc 0 1

def observed {A : Type*} (ρ : ℝ) (S : A → A) (μ : (A → ℝ) → ℝ) (f : A → ℝ) : ℝ :=
  tilted ρ (fun k => μ (f ∘ S^[k]))

def invert (ρ a b : ℝ) : ℝ := (a-ρ*b)/(1-ρ)

/-- One common downward shift, clipped at the sampling date. -/
def clip (d t : ℝ) : ℝ := max 0 (t-d)

def report (β d : ℝ) (k : ℕ) (t : ℝ) : ℝ := max 0 (β*t - k*d)

def dates {V : Type*} (d : ℝ) (x : V → ℝ) : V → ℝ := fun i => clip d (x i)

def zeroTest {V : Type*} (v : V) (x : V → ℝ) : ℝ := if x v ≤ 0 then 1 else 0

end CalibratedDates
