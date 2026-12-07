module

public import PatternScreen.Model

set_option autoImplicit false

public section

namespace PatternScreen

open scoped BigOperators

theorem projection_mass_upper {H J : Type*} [DecidableEq J]
    (mass : H → ℝ) (projection : H → J) (h : H) (hn : ∀ h', 0 ≤ mass h')
    (hs : Summable (fun h' => if projection h' = projection h then mass h' else 0)) :
    mass h ≤ restrictedMass mass projection (projection h) := by
  sorry

theorem multiply_symbol_bounds {C : Type*} (cols : Finset C) (E cap : C → ℝ)
    (hn : ∀ c ∈ cols, 0 ≤ E c) (hb : ∀ c ∈ cols, E c ≤ cap c) :
    (∏ c ∈ cols, E c) ≤ ∏ c ∈ cols, cap c := by
  sorry

theorem candidate_mass_bound (p pBound e eBound : ℝ)
    (hp : 0 ≤ p) (he : 0 ≤ e) (hpBound : p ≤ pBound) (heBound : e ≤ eBound) :
    p * e ≤ pBound * eBound := by
  sorry

theorem same_uniform_acceptance (u scale actual : ℝ) (bounds : List ℝ)
    (hs : 0 ≤ scale) (hb : ∀ b ∈ bounds, actual ≤ b) :
    screenedAccept u scale actual bounds ↔
      u < acceptThreshold scale actual := by
  sorry

theorem detailed_balance (wx wy qxy qyx : ℝ)
    (hx : 0 < wx) (hy : 0 < wy) (hqxy : 0 < qxy) (hqyx : 0 < qyx) :
    wx * qxy * acceptThreshold (qyx / (wx * qxy)) wy =
      wy * qyx * acceptThreshold (qxy / (wy * qyx)) wx := by
  sorry

theorem block_coefficient_formula (c d f : ℝ) (a b : ℕ) :
    convolve (tail c) (convolvePower (deadFamily c d f) a) b =
      blockFormula c d f a b := by
  sorry

theorem block_reversal (rho d f : ℝ) (a b : ℕ) :
    rho ^ a * blockFormula (rho * d) d f a b =
      rho ^ b * blockFormula (rho * d) d f b a := by
  sorry

theorem pair_pattern_reversal (rho alpha d f : ℝ) (gaps : List (ℕ × ℕ)) :
    pairPattern rho alpha (rho * d) d f gaps =
      pairPattern rho alpha (rho * d) d f (gaps.map fun v => (v.2, v.1)) := by
  sorry

end PatternScreen
