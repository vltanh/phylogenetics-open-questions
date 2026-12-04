import Mathlib

open Filter MeasureTheory
open scoped BigOperators Topology

namespace QuartetModelEffects

abbrev State := Fin 2 × Fin 2
abbrev Pattern := Fin 4 → State

def zero : State := (0, 0)
def transition : State := (1, 1)

def plus (a b : State) : State := (a.1 + b.1, a.2 + b.2)

def character (a g : State) : ℝ :=
  if a.1 * g.1 + a.2 * g.2 = 0 then 1 else -1

def jump (β : ℝ) (g : State) : ℝ :=
  if g = zero then 0 else if g = transition then 1 - 2 * β else β

def eigen (β : ℝ) (a : State) : ℝ :=
  ∑ g : State, jump β g * (1 - character a g)

def jumpSquare (β : ℝ) : ℝ := ∑ g : State, (jump β g) ^ 2

def RateConditions (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ r ∂μ, 0 < r) ∧
    Integrable (fun r : ℝ => r) μ ∧ Integrable (fun r : ℝ => r ^ 2) μ ∧
      (∫ r, r ∂μ) = 1

noncomputable def laplace (μ : Measure ℝ) (s : ℝ) : ℝ :=
  ∫ r, Real.exp (-s * r) ∂μ

noncomputable def laplaceFirst (μ : Measure ℝ) (s : ℝ) : ℝ :=
  ∫ r, r * Real.exp (-s * r) ∂μ

noncomputable def kernel (β t : ℝ) (g : State) : ℝ :=
  (∑ a : State, character a g * Real.exp (-(eigen β a) * t)) / 4

noncomputable def gammaRate (k : ℝ) : Measure ℝ :=
  volume.withDensity fun r => ENNReal.ofReal
    (if 0 < r then k ^ k / Real.Gamma k * r ^ (k - 1) * Real.exp (-k * r) else 0)

noncomputable def patternMass (β : ℝ) (μ : Measure ℝ) (ell τ : ℝ) (x : Pattern) : ℝ :=
  ∫ r, (∑ c : State, ∑ g : State,
    kernel β (r * τ) g *
    kernel β (r * ell) (plus (x 0) c) * kernel β (r * ell) (plus (x 1) c) *
    kernel β (r * ell) (plus (x 2) (plus c g)) *
    kernel β (r * ell) (plus (x 3) (plus c g))) / 4 ∂μ

noncomputable def weight (β : ℝ) (μ : Measure ℝ) (ell : ℝ) (a : State) : ℝ :=
  1 / (4 * laplaceFirst μ (2 * eigen β a * ell))

noncomputable def njScaleSq (β : ℝ) (μ : Measure ℝ) (ell : ℝ) : ℝ :=
  ∑ a ∈ Finset.univ.erase zero, ∑ b ∈ Finset.univ.erase zero,
    weight β μ ell a * weight β μ ell b *
    (∫ r, (Real.exp (-(eigen β (plus a b)) * r * ell) -
      Real.exp (-(eigen β a + eigen β b) * r * ell)) ^ 2 ∂μ)

noncomputable def infoVariance (β : ℝ) (μ : Measure ℝ) (ell : ℝ) : ℝ :=
  2 * (∫ r, (∑ g : State, (kernel β (r * ell) g) ^ 2) ^ 2 -
    (∑ g : State, (kernel β (r * ell) g) ^ 4) ∂μ)

noncomputable def infoSlope (β : ℝ) (μ : Measure ℝ) (ell : ℝ) : ℝ :=
  (∑ a : State, ∑ b : State, eigen β (plus a b) *
     laplaceFirst μ (2 * (eigen β a + eigen β b) * ell)) / 16

noncomputable def mpScaleSq (β : ℝ) (μ : Measure ℝ) (ell : ℝ) : ℝ :=
  infoVariance β μ ell / (infoSlope β μ ell) ^ 2

noncomputable def scale (NJ : Bool) (β : ℝ) (μ : Measure ℝ) (ell : ℝ) : ℝ :=
  Real.sqrt (if NJ then njScaleSq β μ ell else mpScaleSq β μ ell)

noncomputable def symmetricNormalCdf (u : ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, if z.1 ≤ u ∧ z.2 ≤ u then
    Real.exp (-(2 / 3 : ℝ) * (z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2)) /
      (Real.pi * Real.sqrt 3) else 0

noncomputable def empirical {m : ℕ} (sample : Fin m → Pattern) (a : State)
    (i j : Fin 4) : ℝ :=
  (∑ t : Fin m, character a (sample t i) * character a (sample t j)) / m

noncomputable def invL (μ : Measure ℝ) (u : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ laplace μ t ≤ u}

abbrev Contrast := Fin 4 → Fin 4 → ℝ

def correctQuartet (d : Contrast) : Prop :=
  d 0 1 + d 2 3 < d 0 2 + d 1 3 ∧ d 0 1 + d 2 3 < d 0 3 + d 1 2

noncomputable def njCorrect {m : ℕ} (β : ℝ) (μ : Measure ℝ)
    (sample : Fin m → Pattern) : Prop :=
  let U := fun i j => (empirical sample (1, 0) i j + empirical sample (0, 1) i j) / 2
  let V := fun i j => empirical sample (1, 1) i j
  let pooled := fun i j => (2 * U i j + V i j) / 3
  if β = 1 / 3 then
    (∀ i j, i ≠ j → 0 < pooled i j) ∧
    correctQuartet (fun i j => (3 / 4 : ℝ) * invL μ (pooled i j))
  else
    (∀ i j, i ≠ j → 0 < U i j ∧ 0 < V i j) ∧
    correctQuartet (fun i j => invL μ (U i j) / 2 + invL μ (V i j) / 4)

def indicates (site : Pattern) (a b c d : Fin 4) : Prop :=
  site a = site b ∧ site c = site d ∧ site a ≠ site c

noncomputable def infoCount {m : ℕ} (sample : Fin m → Pattern) (a b c d : Fin 4) : ℕ := by
  classical
  exact (Finset.univ.filter fun t : Fin m => indicates (sample t) a b c d).card

noncomputable def mpCorrect {m : ℕ} (sample : Fin m → Pattern) : Prop :=
  infoCount sample 0 2 1 3 < infoCount sample 0 1 2 3 ∧
    infoCount sample 0 3 1 2 < infoCount sample 0 1 2 3

noncomputable def success (NJ : Bool) (β : ℝ) (μ : Measure ℝ) (ell h : ℝ) (m : ℕ) : ℝ := by
  classical
  exact ∑ sites : Fin m → Pattern,
    if (if NJ then njCorrect β μ sites else mpCorrect sites) then
      ∏ t : Fin m, patternMass β μ ell (h / Real.sqrt m) (sites t)
    else 0

end QuartetModelEffects
