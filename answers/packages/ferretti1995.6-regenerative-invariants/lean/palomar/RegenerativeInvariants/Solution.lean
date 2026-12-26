module

public import RegenerativeInvariants.Main

@[expose] public section

open scoped BigOperators
open MeasureTheory
noncomputable section

namespace RegenerativeInvariantsChallenge

open RegenerativeInvariants

variable {S Ω : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace Ω]
theorem cycle_moments (P : Transition S) (a : S) (p : S → ℝ)
    (hP : stochastic P) (hI : irreducible P) (hp : stationary P p) :
    0 < p a ∧ (∑' t : Tour S, tourMass P a t) = 1 ∧
      (∀ k : ℕ, Summable (fun t : Tour S => tourMass P a t * (t.length : ℝ)^k)) ∧
      (∀ s, (∑' t : Tour S, tourMass P a t * occupation t s) = p s / p a) ∧
      (∑' t : Tour S, tourMass P a t * t.length) = 1 / p a := by
  exact RegenerativeInvariants.cycle_moments P a p hP hI hp

theorem regenerative_law (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℕ → S) (P : Transition S) (q : S → ℝ) (a : S)
    (hP : stochastic P) (hI : irreducible P) (hq : isLaw q)
    (hX : ∀ n s, MeasurableSet {ω | X ω n = s})
    (hLaw : finitePathLaw μ X P q) :
    ∃ hits : Ω → ℕ → ℕ, (∀ᵐ ω ∂μ, validReturns X a hits ω) ∧
      iidTours μ (fun ω j => tourAt X hits ω j) P a ∧
      ∀ j t, MeasurableSet {ω | tourAt X hits ω j = t} := by
  exact RegenerativeInvariants.regenerative_law μ X P q a hP hI hq hX hLaw

theorem group_expectations (P : Transition S) (a : S) (p : S → ℝ)
    (hP : stochastic P) (hI : irreducible P) (hp : stationary P p)
    (d : ℕ) (hd : 0 < d) (c : Form S d) :
    (∑' g : Fin d → Tour S, groupMass P a g * groupScore c g) =
      (p a)⁻¹ ^ d * evaluate c p ∧
    (∑' g : Fin d → Tour S, groupMass P a g * groupLength g) = (p a)⁻¹ ^ d ∧
    Summable (fun g : Fin d → Tour S => groupMass P a g * (groupScore c g)^2) ∧
    Summable (fun g : Fin d → Tour S => groupMass P a g * (groupLength g)^2) := by
  exact RegenerativeInvariants.group_expectations P a p hP hI hp d hd c

theorem inference (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Transition S) (a : S) (p : S → ℝ) (d : ℕ) (c : Form S d)
    (X : Ω → ℕ → S) (hits : Ω → ℕ → ℕ)
    (hP : stochastic P) (hI : irreducible P) (hp : stationary P p) (hd : 0 < d)
    (hh : ∀ᵐ ω ∂μ, validReturns X a hits ω)
    (hTours : iidTours μ (fun ω j => tourAt X hits ω j) P a)
    (hMeas : ∀ j t, MeasurableSet {ω | tourAt X hits ω j = t}) :
    let U ω j := groupScore c (batches X hits ω j)
    let V ω j := groupLength (batches (d := d) X hits ω j)
    let σsq := ∫ ω, (U ω 0 - (p a)⁻¹ ^ d * evaluate c p)^2 ∂μ
    (∀ n > 0, (∫ ω, sampleMean (U ω) n ∂μ) = (p a)⁻¹ ^ d * evaluate c p) ∧
    (∀ᵐ ω ∂μ, Filter.Tendsto (fun n => sampleMean (U ω) n / sampleMean (V ω) n)
      Filter.atTop (nhds (evaluate c p))) ∧
    (0 < σsq → evaluate c p = 0 → ∀ z : ℝ,
      Filter.Tendsto (fun n => μ.real {ω | studentized (U ω) n ≤ z})
        Filter.atTop (nhds (normalCDF z))) ∧
    (0 < σsq → evaluate c p ≠ 0 → ∀ z : ℝ,
      Filter.Tendsto (fun n => μ.real {ω | z < |studentized (U ω) n|})
        Filter.atTop (nhds 1)) := by
  exact RegenerativeInvariants.inference μ P a p d c X hits hP hI hp hd hh hTours hMeas

theorem fixed_horizon (completed required : ℕ) (rejectAtCompletion : Prop) :
    horizonReject completed required rejectAtCompletion → rejectAtCompletion := by
  exact RegenerativeInvariants.fixed_horizon completed required rejectAtCompletion

theorem example_moments :
    let first : ℝ := 1 / 4
    let second : ℝ := 1 / 2
    let μ := first / second
    let ν := first * (2 - second) / second ^ 2
    let p0 := second / (first + second)
    let p1 := first / (first + second)
    (p0 - 2*p1)^2 = 0 ∧ (1 - 2*μ)^2 = 0 ∧
      (1 - 4*μ + 4*ν)^2 = 25 ∧
      p0*(1-first) + (p0*first + p1*second)/4 + 4*p1*(1-second) = 5/4 := by
  exact RegenerativeInvariants.example_moments

end RegenerativeInvariantsChallenge
