module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

-- BEGIN SHARED DEFINITIONS
noncomputable section

namespace ReversibleTriples

open MeasureTheory
open scoped BigOperators

/-- A scalar finite-interval Laplace transform, including its removable singularity. -/
def laplaceWindow (z h : ℝ) : ℝ :=
  if z = 0 then h else (1 - Real.exp (-z * h)) / z

/-- A symmetric divided difference of decaying exponentials. This combines
the finite Laplace transform with its damping factor before evaluation. -/
def decayBridge (u v h : ℝ) : ℝ :=
  if u = v then h * Real.exp (-u * h)
  else (Real.exp (-v * h) - Real.exp (-u * h)) / (u - v)

/-- Two lineages above the species root; `b` is their coalescence rate and `t`
is the mutation-rate multiplier of the root population. -/
def rootResponse (b t z : ℝ) : ℝ := b / (b + 2 * t * z)

/-- Action of one finite-state transition kernel on a leaf observable. -/
def kernelAction {S : Type*} [Fintype S]
    (K : S → S → ℝ) (f : S → ℝ) (x : S) : ℝ :=
  ∑ y, K x y * f y

/-- The stationary triple product of three observables. -/
def tripleCoefficient {S : Type*} [Fintype S]
    (π f g k : S → ℝ) : ℝ :=
  ∑ x, π x * f x * g x * k x

/-- The actual finite-state gene-tree moment on `((A,B),C)`, evaluated by
conditioning at its two internal vertices. `K` is the cherry-to-root edge;
`A`, `B`, `C` are the three pendant transition kernels. -/
def geneMoment {S : Type*} [Fintype S]
    (π : S → ℝ) (K A B C : S → S → ℝ) (f g k : S → ℝ) : ℝ :=
  ∑ root, π root *
    (∑ cherry, K root cherry * kernelAction A f cherry * kernelAction B g cherry) *
    kernelAction C k root

/-- The early-AB coalescent history integral. `u` is the coalescence time
within the AB population and `w` the root-population waiting time.
The terminal deterministic mutation exposures are factored out. -/
def earlyHistory (a b h r t x y z : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..h, a * Real.exp (-a * u) *
    (∫ w : ℝ in Set.Ioi 0, b * Real.exp (-b * w) *
      Real.exp (-(r * (x + y) * u + r * z * (h - u) + 2 * t * z * w)))

/-- One above-root gene-tree topology. Its first event has density
`b exp(-3 b u)` (not `3 b exp(-3 b u)`), since a designated pair coalesces.
`L` is the sum of the three spectral decay rates and `z` the outgroup rate. -/
def lateHistory (b t L z : ℝ) : ℝ :=
  ∫ u : ℝ in Set.Ioi 0, b * Real.exp (-3 * b * u) *
    (∫ w : ℝ in Set.Ioi 0, b * Real.exp (-b * w) *
      Real.exp (-(t * L * u + 2 * t * z * w)))

/-- The MSC mixture of the early and three above-root histories, for a
spectral coefficient `c`. Terminal exposures are `A`, `B`, `C`; mutation
multipliers are `r` in AB and `t` above the species root. -/
def historyMoment (c a b h r t A B C x y z : ℝ) : ℝ :=
  c * Real.exp (-(A * x + B * y + C * z)) *
    (earlyHistory a b h r t x y z +
      Real.exp (-(a + r * (x + y)) * h) *
        (lateHistory b t (x + y + z) x +
          lateHistory b t (x + y + z) y +
          lateHistory b t (x + y + z) z))

/-- A closed expression for `historyMoment`, with no genealogy integrals. -/
def closedMoment (c a b h r t A B C x y z : ℝ) : ℝ :=
  c * Real.exp (-(A * x + B * y + C * z)) *
    (a * rootResponse b t z * Real.exp (-r * z * h) *
        laplaceWindow (a + r * (x + y - z)) h +
      Real.exp (-(a + r * (x + y)) * h) *
        (b / (3 * b + t * (x + y + z))) *
        (rootResponse b t x + rootResponse b t y + rootResponse b t z))

/-- Analysis in a finite feature basis. -/
def analyse {S I : Type*} [Fintype S]
    (φ : I → S → ℝ) (f : S → ℝ) (i : I) : ℝ :=
  ∑ x, φ i x * f x

/-- Synthesis in a dual finite feature basis. -/
def synthesise {S I : Type*} [Fintype I]
    (ψ : I → S → ℝ) (g : I → ℝ) (x : S) : ℝ :=
  ∑ i, ψ i x * g i

/-- All triple moments, with the three finite sums written in evaluation order. -/
def analyseTriple {S I : Type*} [Fintype S]
    (φ : I → S → ℝ) (p : S → S → S → ℝ) (i j k : I) : ℝ :=
  analyse φ (fun c => analyse φ (fun b => analyse φ (fun a => p a b c) i) j) k

/-- Tensor-product inversion, reversing the three analysis steps. -/
def synthesiseTriple {S I : Type*} [Fintype I]
    (ψ : I → S → ℝ) (m : I → I → I → ℝ) (a b c : S) : ℝ :=
  synthesise ψ (fun i => synthesise ψ (fun j => synthesise ψ (fun k => m i j k) c) b) a

end ReversibleTriples

end
-- END SHARED DEFINITIONS
