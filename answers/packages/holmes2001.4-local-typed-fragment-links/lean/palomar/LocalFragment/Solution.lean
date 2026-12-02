import LocalFragment.Defs

open scoped BigOperators
open LocalFragment

namespace LocalFragmentChallenge

theorem marked_birth_balance (born deleted mark : ℝ) (n : ℕ)
    (positiveDeath : 0 < deleted) :
    let k := born / deleted
    (1 - k) * k ^ n * (born * mark) =
      (1 - k) * k ^ (n + 1) * mark * deleted := by
  dsimp
  rw [pow_succ]
  field_simp [ne_of_gt positiveDeath]
  <;> ring

theorem emitting_row_sum {X C : Type*} [Fintype X] [Fintype C]
    [DecidableEq X] [DecidableEq C]
    (rho : ℝ) (next : X → X → ℝ) (stop : X → ℝ) (prior : C → ℝ)
    (params : ∀ x, (∑ y, next x y) + stop x = 1)
    (priorSum : ∑ c, prior c = 1) (state : X × C) :
    (∑ dest : X × C, expandMove rho next prior state dest) +
      (1 - rho) * stop state.1 = 1 := by
  sorry

theorem shared_class_fragment {A C : Type*} [Fintype C]
    (rho : ℝ) (prior : C → ℝ) (emit : C → A → ℝ) (first : A) (remaining : List A) :
    (∑ c, prior c * emit c first *
      (remaining.map (fun a => rho * emit c a)).prod * (1 - rho)) =
      untypedBlock rho prior emit (first :: remaining) := by
  sorry

theorem affine_gap_run (opening closing rho self : ℝ) (extra : ℕ) :
    expandedRun opening closing rho self extra =
      opening * closing * (1 - rho) * (continuation rho self) ^ extra := by
  sorry

theorem invert_gap_length_pgf (b alpha s h : ℝ)
    (lowerB : 0 ≤ b) (upperB : b < 1) (lowerAlpha : 0 ≤ alpha) (upperAlpha : alpha < 1)
    (lowerS : 0 ≤ s) (upperS : s < 1) (lowerH : 0 ≤ h) (upperH : h ≤ 1)
    (gapGeom : compounded b h = positiveGeom alpha s) :
    h = positiveGeom ((alpha - b) / (1 - b)) s := by
  sorry

theorem covariance_of_shared_rate {C : Type*} [Fintype C] (prior h : C → ℝ)
    (total : ∑ c, prior c = 1) :
    mixCovariance prior h = ∑ c, prior c * (h c - mixMean prior h) ^ 2 := by
  sorry

end LocalFragmentChallenge
