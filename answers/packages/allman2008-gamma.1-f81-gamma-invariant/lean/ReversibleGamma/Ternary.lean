module

public import ReversibleGamma.Spectra
public import ReversibleGamma.Analysis

@[expose] public noncomputable section

namespace ReversibleGamma

/-- In the zero-cubic case the remaining ternary mixed moments determine the rate law.
When both cubics vanish, label the modes in increasing order. -/
theorem ternary_rates (r s : Rates) (g k : Fork) (ρ κ : ℝ)
    (hn : κ = 0 → ρ ≠ 0) (hg : κ = 0 → g.m < g.n) (hk : κ = 0 → k.m < k.n)
    (eq : forkData ρ κ r g = forkData ρ κ s k) : r = s := by
  sorry

end ReversibleGamma
