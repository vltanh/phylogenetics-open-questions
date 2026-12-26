module

public import OptimalQuartetRates.Defs

@[expose] public noncomputable section
namespace OptimalQuartetRates
open Real Filter

theorem conditionalGap (s t w : ℝ) (larger : t < s) :
    let p := (1 + w + s - 2*t) / 8
    let q := (1 + w - s) / 8
    p - q = (s - t)/4 ∧ q < p := by
  dsimp
  constructor
  · ring
  · linarith

theorem clockPairs (r x y z : ℝ) (hr : 0 < r) (first : x < y) (second : y < z) :
    exp (-r*y) + exp (-r*z) < exp (-r*x) + exp (-r*z) ∧
    2*exp (-r*z) < exp (-r*x) + exp (-r*y) ∧
    exp (-r*y)*exp (-r*z) < exp (-r*x)*exp (-r*z) ∧
    exp (-r*z)^2 < exp (-r*x)*exp (-r*y) := by
  have a : exp (-r*y) < exp (-r*x) := exp_lt_exp.mpr (by nlinarith)
  have b : exp (-r*z) < exp (-r*y) := exp_lt_exp.mpr (by nlinarith)
  refine ⟨by linarith, by linarith, mul_lt_mul_of_pos_right a (exp_pos _), ?_⟩
  rw [sq]
  exact mul_lt_mul (b.trans a) b.le (exp_pos _) (exp_pos _).le

theorem geneEndpointComparison (g : ℝ → ℝ) (r : ℝ)
    (better : 1/3 < g r)
    (slow : Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (1/3)))
    (fast : Tendsto g atTop (nhds (1/3))) :
    (∀ᶠ x in nhdsWithin 0 (Set.Ioi 0), g x < g r) ∧
    (∀ᶠ x in atTop, g x < g r) := by
  exact ⟨slow.eventually (eventually_lt_nhds better), fast.eventually (eventually_lt_nhds better)⟩

end OptimalQuartetRates
