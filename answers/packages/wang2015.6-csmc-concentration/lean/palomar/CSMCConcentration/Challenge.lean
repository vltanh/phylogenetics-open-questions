module

public import Mathlib

@[expose] public section

namespace CSMCConcentrationChallenge

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]

structure Model (S : Type*) [MeasurableSpace S] where
  initial : S
  proposal : ℕ → Kernel S S
  markov : ∀ j, IsMarkovKernel (proposal j)
  weight : ℕ → S → S → ℝ
  measWeight : ∀ j, Measurable (Function.uncurry (weight j))

structure Draws (S Ω : Type*) where
  parent : (N : ℕ) → ℕ → Fin (N + 1) → Ω → S
  child : (N : ℕ) → ℕ → Fin (N + 1) → Ω → S
  past : ℕ → ℕ → MeasurableSpace Ω

def one : S → ℝ := fun _ => 1

noncomputable def applyKernel (d : Model S) (j : ℕ) (g : S → S → ℝ) (x : S) :=
  ∫ y, g x y ∂(d.proposal j x)

noncomputable def Q (d : Model S) (j : ℕ) (f : S → ℝ) : S → ℝ :=
  applyKernel d j (fun x y => d.weight j x y * f y)

/-- Propagate the given number of transitions starting at the given rank. -/
noncomputable def semigroup (d : Model S) : ℕ → ℕ → (S → ℝ) → S → ℝ
  | 0, _, f => f
  | steps + 1, rank, f => Q d rank (semigroup d steps (rank + 1) f)

noncomputable def exactValue (d : Model S) (r : ℕ) (f : S → ℝ) : ℝ :=
  semigroup d r 0 f d.initial

/-- N is one less than the number of particles. A batch labeled r takes rank
r to rank r + 1. Multiplication by the empirical mass implements absorption. -/
noncomputable def estimate (d : Model S) (a : Draws S Ω) (N : ℕ) :
    ℕ → (S → ℝ) → Ω → ℝ
  | 0, f, _ => f d.initial
  | r + 1, f, ω =>
    estimate d a N r one ω *
      (∑ i, d.weight r (a.parent N r i ω) (a.child N r i ω) * f (a.child N r i ω)) /
        ((N : ℝ) + 1)

noncomputable def posterior (d : Model S) (r : ℕ) (f : S → ℝ) : ℝ :=
  exactValue d r f / exactValue d r one

noncomputable def posteriorEstimate
    (d : Model S) (a : Draws S Ω) (N r : ℕ) (f : S → ℝ) (ω : Ω) : ℝ :=
  estimate d a N r f ω / estimate d a N r one ω

def Bounded (f : S → ℝ) (M : ℝ) : Prop := ∀ x, |f x| ≤ M

def BoundedWeights (d : Model S) (R : ℕ) (B : ℝ) : Prop :=
  ∀ r < R, ∀ x y, 0 ≤ d.weight r x y ∧ d.weight r x y ≤ B

/-- The conditional iid pair sampling law, tested against products of bounded
measurable functions on pairs. At zero mass the batch has no effect. -/
def MultinomialDraws (μ : Measure Ω) (d : Model S) (a : Draws S Ω) (R : ℕ) : Prop :=
  (∀ N r, a.past N r ≤ ‹MeasurableSpace Ω›) ∧
  (∀ N r, a.past N r ≤ a.past N (r + 1)) ∧
  (∀ N r, ∀ i : Fin (N + 1),
    @Measurable Ω S (a.past N (r + 1)) ‹MeasurableSpace S› (a.parent N r i) ∧
    @Measurable Ω S (a.past N (r + 1)) ‹MeasurableSpace S› (a.child N r i)) ∧
  ∀ N r, r < R →
    ∀ g : Fin (N + 1) → S → S → ℝ,
      (∀ i, Measurable (Function.uncurry (g i))) →
      (∀ i, ∃ C : ℝ, ∀ x y, |g i x y| ≤ C) →
      ∀ A : Set Ω, @MeasurableSet Ω (a.past N r) A →
        (∀ ω ∈ A, 0 < estimate d a N r one ω) →
        (∫ ω in A, ∏ i, g i (a.parent N r i ω) (a.child N r i ω) ∂μ) =
          ∫ ω in A, ∏ i, estimate d a N r (applyKernel d r (g i)) ω /
                               estimate d a N r one ω ∂μ

noncomputable def asymptoticVariance
    (d : Model S) (R : ℕ) (f : S → ℝ) : ℝ :=
  ∑ r ∈ Finset.range R,
    let Z := exactValue d r one
    let g := semigroup d (R - (r + 1)) (r + 1) f
    let first := exactValue d r (Q d r g)
    let second := exactValue d r
      (applyKernel d r (fun x y => (d.weight r x y * g y) ^ 2))
    Z * second - first ^ 2

/-- Characteristic-function form of convergence to a centered Gaussian with variance v. -/
def NormalLimit (μ : Measure Ω) (Y : ℕ → Ω → ℝ) (v : ℝ) : Prop :=
  ∀ u : ℝ, Tendsto
    (fun N => ∫ ω, Complex.exp (Complex.I * ((u * Y N ω : ℝ) : ℂ)) ∂μ) atTop
    (nhds (Complex.exp ((-(u ^ 2 * v / 2) : ℝ) : ℂ)))



/-- Theorem 1. Unbiasedness, both tail bounds, and almost sure convergence. -/
theorem concentration (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : Model S) (a : Draws S Ω) (R : ℕ) (B M : ℝ) (f : S → ℝ)
    (hR : 0 < R) (hB : 0 < B) (hM : 0 < M) (hf : Measurable f) (hb : Bounded f M)
    (hw : BoundedWeights d R B) (hZ : 0 < exactValue d R one)
    (hs : MultinomialDraws μ d a R) :
    (∀ N : ℕ, (∫ ω, estimate d a N R f ω ∂μ) = exactValue d R f) ∧
    (∀ (N : ℕ) (t : ℝ), 0 < t →
      (μ {ω | t ≤ |estimate d a N R f ω - exactValue d R f|}).toReal ≤
        2 * Real.exp (-(((N : ℝ) + 1) * t ^ 2) / (2 * R * M ^ 2 * B ^ (2 * R)))) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun N => estimate d a N R f ω) atTop (nhds (exactValue d R f))) ∧
    (∀ (N : ℕ) (t : ℝ), 0 < t → t ≤ 2 * M →
      (μ {ω | t ≤ |posteriorEstimate d a N R f ω - posterior d R f|}).toReal ≤
        2 * Real.exp (-(((N : ℝ) + 1) * exactValue d R one ^ 2) / (8 * R * B ^ (2 * R))) +
        2 * Real.exp (-(((N : ℝ) + 1) * t ^ 2 * exactValue d R one ^ 2) /
          (32 * R * M ^ 2 * B ^ (2 * R)))) := by
  sorry

/-- Theorem 2. Normal limits for unnormalized integrals and posterior ratios.
The normalizer statement follows by taking a constant unit test. -/
theorem centralLimits (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : Model S) (a : Draws S Ω) (R : ℕ) (B M : ℝ) (f : S → ℝ)
    (hR : 0 < R) (hB : 0 < B) (hM : 0 < M) (hf : Measurable f) (hb : Bounded f M)
    (hw : BoundedWeights d R B) (hZ : 0 < exactValue d R one)
    (hs : MultinomialDraws μ d a R) :
    NormalLimit μ (fun N ω =>
      Real.sqrt ((N : ℝ) + 1) * (estimate d a N R f ω - exactValue d R f))
      (asymptoticVariance d R f) ∧
    NormalLimit μ (fun N ω =>
      Real.sqrt ((N : ℝ) + 1) * (posteriorEstimate d a N R f ω - posterior d R f))
      (asymptoticVariance d R (fun x => f x - posterior d R f) / exactValue d R one ^ 2) := by
  sorry

end CSMCConcentrationChallenge
