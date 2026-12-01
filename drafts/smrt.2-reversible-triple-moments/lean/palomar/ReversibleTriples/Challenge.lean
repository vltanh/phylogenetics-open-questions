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

noncomputable section
namespace ReversibleTriplesChallenge
open ReversibleTriples MeasureTheory
open scoped BigOperators

/-- Lemma 2.1(a). Independent statement; intentional proof hole. -/
theorem integral_laplaceWindow (z h : ℝ) :
    (∫ u in (0 : ℝ)..h, Real.exp (-z * u)) = laplaceWindow z h := by
  sorry

/-- Lemma 2.1(b). Independent statement; intentional proof hole. -/
theorem continuous_laplaceWindow :
    Continuous (fun p : ℝ × ℝ => laplaceWindow p.1 p.2) := by
  sorry

/-- Lemma 2.1(c). Independent statement; intentional proof hole. -/
theorem laplaceWindow_nonneg {z h : ℝ} (hh : 0 ≤ h) :
    0 ≤ laplaceWindow z h := by
  sorry

/-- Lemma 2.1(d). Independent statement; intentional proof hole. -/
theorem decayBridge_eq (u v h : ℝ) :
    decayBridge u v h = Real.exp (-v * h) * laplaceWindow (u - v) h := by
  sorry

/-- Lemma 2.1(e). Independent statement; intentional proof hole. -/
theorem decayBridge_symm (u v h : ℝ) : decayBridge u v h = decayBridge v u h := by
  sorry

/-- Lemma 2.1(f). Independent statement; intentional proof hole. -/
theorem decayBridge_nonneg (u v : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ decayBridge u v h := by
  sorry

/-- Lemma 2.2 (finite-kernel identity). Independent statement; intentional proof hole. -/
theorem geneMoment_factor {S : Type*} [Fintype S]
    (π f g k : S → ℝ) (K A B C : S → S → ℝ) (ea eb ec ee : ℝ)
    (balance : ∀ u v, π u * K u v = π v * K v u)
    (hA : ∀ u, kernelAction A f u = ea * f u)
    (hB : ∀ u, kernelAction B g u = eb * g u)
    (hC : ∀ u, kernelAction C k u = ec * k u)
    (hK : ∀ u, kernelAction K k u = ee * k u) :
    geneMoment π K A B C f g k =
      ea * eb * ec * ee * tripleCoefficient π f g k := by
  sorry

/-- Lemma 2.2 (spectral specialization). Independent statement; intentional proof hole. -/
theorem geneMoment_spectral {S : Type*} [Fintype S]
    (π f g k : S → ℝ) (K A B C : S → S → ℝ) (α β γ ε x y z : ℝ)
    (balance : ∀ u v, π u * K u v = π v * K v u)
    (hA : ∀ u, kernelAction A f u = Real.exp (-x * α) * f u)
    (hB : ∀ u, kernelAction B g u = Real.exp (-y * β) * g u)
    (hC : ∀ u, kernelAction C k u = Real.exp (-z * γ) * k u)
    (hK : ∀ u, kernelAction K k u = Real.exp (-z * ε) * k u) :
    geneMoment π K A B C f g k =
      tripleCoefficient π f g k * Real.exp (-(x * α + y * β + z * (γ + ε))) := by
  sorry

/-- Theorem 3.1. Independent statement; intentional proof hole. -/
theorem historyMoment_closed (c a b h r t A B C x y z : ℝ)
    (hx : 0 < b + 2 * t * x) (hy : 0 < b + 2 * t * y)
    (hz : 0 < b + 2 * t * z) (hL : 0 < 3 * b + t * (x + y + z)) :
    historyMoment c a b h r t A B C x y z =
      closedMoment c a b h r t A B C x y z := by
  sorry

/-- Theorem 3.1 (physical-domain corollary). Independent statement; intentional proof hole. -/
theorem historyMoment_closed_nonneg (c a h r A B C : ℝ) {b t x y z : ℝ}
    (hb : 0 < b) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    historyMoment c a b h r t A B C x y z =
      closedMoment c a b h r t A B C x y z := by
  sorry

/-- Theorem 3.2. Independent statement; intentional proof hole. -/
theorem triple_inversion {S I : Type*} [Fintype S] [Fintype I] [DecidableEq S]
    (φ ψ : I → S → ℝ)
    (complete : ∀ x y, (∑ i, ψ i x * φ i y) = if x = y then 1 else 0)
    (p : S → S → S → ℝ) (a b c : S) :
    synthesiseTriple ψ (analyseTriple φ p) a b c = p a b c := by
  sorry

/-- Corollary 3.3. Independent statement; intentional proof hole. -/
theorem clock_formula (c a b s h x y z : ℝ) :
    closedMoment c a b h 1 1 s s (s + h) x y z =
      c * Real.exp (-(x + y + z) * s) *
        (a * rootResponse b 1 z * Real.exp (-2 * z * h) *
            laplaceWindow (a + x + y - z) h +
          Real.exp (-(a + x + y + z) * h) *
            (b / (3 * b + x + y + z)) *
            (rootResponse b 1 x + rootResponse b 1 y + rootResponse b 1 z)) := by
  sorry

/-- Corollary 3.4. Independent statement; intentional proof hole. -/
theorem zero_mode (a b h r t A B C : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    closedMoment 1 a b h r t A B C 0 0 0 = 1 := by
  sorry

/-- Corollary 3.5. Independent statement; intentional proof hole. -/
theorem cherry_symmetry (c a b h r t A B C x y z : ℝ) :
    closedMoment c a b h r t A B C x y z =
      closedMoment c a b h r t B A C y x z := by
  sorry

/-- Corollary 3.6. Independent statement; intentional proof hole. -/
theorem finite_mixture_closed {I : Type*} [Fintype I]
    (w c a b h r t A B C x y z : I → ℝ)
    (hx : ∀ i, 0 < b i + 2 * t i * x i)
    (hy : ∀ i, 0 < b i + 2 * t i * y i)
    (hz : ∀ i, 0 < b i + 2 * t i * z i)
    (hL : ∀ i, 0 < 3 * b i + t i * (x i + y i + z i)) :
    (∑ i, w i * historyMoment (c i) (a i) (b i) (h i) (r i) (t i)
      (A i) (B i) (C i) (x i) (y i) (z i)) =
    ∑ i, w i * closedMoment (c i) (a i) (b i) (h i) (r i) (t i)
      (A i) (B i) (C i) (x i) (y i) (z i) := by
  sorry

end ReversibleTriplesChallenge
end
