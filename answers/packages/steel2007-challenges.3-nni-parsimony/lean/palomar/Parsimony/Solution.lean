module
public import Parsimony.Main
@[expose] public noncomputable section
namespace ParsimonyChallenge
open Parsimony

/-- Lemma 1. An actual score difference has this expression in the conditional singleton biases. -/
theorem localFormula (v : EdgeView) (hv : bounded v 0 (1/2))
    (hs : 0 < present v.a ∧ 0 < present v.b ∧ 0 < present v.c ∧ 0 < present v.d) :
    meanGap v = present v.a * present v.b * present v.c * present v.d / 4 *
      (bias v.a * bias v.b + bias v.c * bias v.d -
      (1 - 2*v.q) * (bias v.a * bias v.c + bias v.b * bias v.d)) := Parsimony.localFormula v hv hs

/-- Theorem 2. Expectation and the per-neighbour finite-sample guarantee, before taking the union bound. -/
theorem shortEdges (v : EdgeView) (u P : ℝ) (hu : 0 < u) (hv : bounded v u P)
    (hP : P ≤ 1/64) (hP2 : P^2 ≤ u/16) (m : ℕ) :
    v.q/2 ≤ meanGap v ∧ bad v m ≤ Real.exp (-(m : ℝ)*v.q/8) := Parsimony.shortEdges v u P hu hv hP hP2 m

/-- Theorem 3. A uniform NNI gap and tail throughout each rate interval in the table. -/
theorem rowGap (v : EdgeView) (hv : rowBounded v) (m : ℕ) :
    1/500 < meanGap v ∧ bad v m ≤ Real.exp (-(m : ℝ)/(2*500^2)) := Parsimony.rowGap v hv m

/-- Theorem 4. Equal positive expected edge lengths through one tenth. -/
theorem lengthTenth (v : EdgeView) (t : ℝ) (ht : 0 < t) (hsmall : t ≤ 1/10)
    (hv : bounded v ((1-Real.exp (-2*t))/2) ((1-Real.exp (-2*t))/2)) :
    0 < meanGap v := Parsimony.lengthTenth v t ht hsmall hv

theorem sharp (p : ℝ) (hp : 0 < p) (hp' : p < 1/2) :
    (Region p ∧ ∀ v, bounded v p p → 0 < meanGap v) ∨
    (¬ Region p ∧ ∃ n, meanGap (witness p n) < 0) :=
  Parsimony.sharp p hp hp'

theorem threshold : ∃ p₀ : ℝ, 116412549225/10^12 < p₀ ∧ p₀ < 116412549226/10^12 ∧
    (∀ p : ℝ, 0 < p → p ≤ p₀ → ∀ v, bounded v p p → 0 < meanGap v) ∧
    (∀ p : ℝ, 0 < p → p < p₀ → ∃ μ : ℝ, 0 < μ ∧ ∀ v, bounded v p p →
      μ ≤ meanGap v ∧ ∀ m, bad v m ≤ Real.exp (-(m : ℝ)*(μ^2/2))) ∧
    (∀ p : ℝ, p₀ < p → p < 1/2 → ∃ n, meanGap (witness p n) < 0) :=
  Parsimony.threshold

end ParsimonyChallenge
