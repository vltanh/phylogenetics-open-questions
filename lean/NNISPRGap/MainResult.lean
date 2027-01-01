module

public import NNISPRGap.Apply
public import NNISPRGap.LongRun

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

/-- **Main theorem** (`thm:main`). Eventual separation under full-support priors for a family with the stated move and split witnesses. -/
theorem fixed_separation {Ω E X R : Type} [Fintype Ω] [Fintype E] [Fintype R]
    [Fintype X] [DecidableEq Ω] {n : ℕ} (G : Construction Ω E X R n)
    (hn : 5 ≤ n) {L : ℝ} (hL : 1000000 ≤ L) (hs : (n:ℝ) ≤ Real.exp (L/100000))
    {μ : Ω → Measure (E → ℝ)} (hμ : ∀ x, prior (μ x)) :
    ∀ᶠ N : ℕ in Filter.atTop, failure G L μ N ≤
      Real.exp (-((N:ℝ)*Real.exp (-L))/(20000000000*n)) := by
  obtain ⟨q, hq, hqL, ht⟩ := tiny_noise hn hL hs
  subst L
  have hcov : ∀ᶠ N : ℕ in Filter.atTop, ∀ x (d : Fin N → X),
      covered q (G.F x) d (integrated (G.F x) d (μ x)) :=
    Filter.eventually_all.mpr fun x =>
      (eventual_integral (X := X) q G.edges (hμ x)).mono fun _ h => h (G.F x)
  filter_upwards [eventual_abundance q, hcov] with N hab hcovered
  simpa only [failureBound, hq] using both_weights G q hq ht hab hcovered

end NNISPRGap
