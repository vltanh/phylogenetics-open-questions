module

public import ConfidenceNetworks.Defs

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section

namespace ConfidenceNetworks

variable {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}

variable {A : Type*}

def bitMass (x : ℝ) (b : Bool) : ℝ := if b then x else 1-x

def wordMass (x : Fin n → ℝ) (b : Fin n → Bool) := ∏ i, bitMass (x i) (b i)

def heads (b : Fin n → Bool) : ℕ := (univ.filter fun i => b i = true).card

def fair (n k : ℕ) : ℝ :=
  ∑ b : Fin n → Bool, if heads b = k then (1/2 : ℝ)^n else 0

def before (n k : ℕ) : ℝ := ∑ i ∈ range k, fair n i

def spread (n k : ℕ) (u : ℝ) := before n k + u * fair n k

/-- Probability over a continuous uniform tie breaker, conditional on the word. -/
def tieChance (n k : ℕ) (L H : ℝ) : ℝ :=
  volume.real {u : ℝ | u ∈ Set.Icc (0:ℝ) 1 ∧ spread n k u ∈ Set.Ioc L H}

def siteWord (f : A → ℝ → ℝ) (x : Fin n → A) (v : Fin n → ℝ) (z : ℝ) (i : Fin n) :=
  decide (v i ≤ f (x i) z)

def siteInterval (f : A → ℝ → ℝ) (x : Fin n → A) (v : Fin n → ℝ)
    (u L H : ℝ) : Set ℝ :=
  {z | 0 ≤ z ∧ spread n (heads (siteWord f x v z)) u ∈ Set.Ioc L H}

def conditionalSite (f : A → ℝ → ℝ) (x : Fin n → A) (θ L H : ℝ) : ℝ :=
  ∑ b : Fin n → Bool, wordMass (fun i => f (x i) θ) b * tieChance n (heads b) L H

def unitLaw : Measure ℝ := volume.restrict (Set.Icc 0 1)

def lottery (n : ℕ) := (Measure.pi (fun _ : Fin n => unitLaw)).prod unitLaw

def acceptsSite (f : A → ℝ → ℝ) (x : Fin n → A) (θ L H : ℝ) : ℝ :=
  (lottery n).real {u | θ ∈ siteInterval f x u.1 u.2 L H}

def siteProbability [Fintype A] (π : A → ℝ) (f : A → ℝ → ℝ) (θ L H : ℝ) (m : ℕ) : ℝ :=
  ∑ x : Fin m → A, (∏ i, π (x i)) * acceptsSite f x θ L H

def allSiteProbability [Fintype A] (π : A → ℝ) (f : Fin p → A → ℝ → ℝ)
    (θ : Fin p → ℝ) (L H : ℝ) (m : Fin p → ℕ) : ℝ :=
  ∑ x : (j : Fin p) → Fin (m j) → A,
    ∏ j, ((∏ i, π (x j i)) * acceptsSite (f j) (x j) (θ j) L H)

def SiteModel [Fintype A] (π : A → ℝ) (f : A → ℝ → ℝ) (θ : ℝ) : Prop :=
  0 ≤ θ ∧ (∀ x, Monotone (f x)) ∧
  (∀ x z, 0 ≤ f x z ∧ f x z ≤ 1) ∧ (∑ x, π x * f x θ) = 1/2

def meanScore (x z : ℝ) : ℝ := (1 + max 0 (min z 1) - x) / 2

def logRatioScore (a b c z : ℝ) : ℝ := (1 + a - Real.exp (-(max 0 z) / c) * b) / 2

end ConfidenceNetworks
