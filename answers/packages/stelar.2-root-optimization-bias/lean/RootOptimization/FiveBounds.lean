import RootOptimization.FiveTaxon

set_option autoImplicit false

namespace RootOptimization

/-- A uniform gap on a full three-parameter box, derived from the literal
five-taxon coalescent and rerooting computation in `five_advantage`. -/
theorem five_uniform_advantage (u x y : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 1 / 2 ≤ y) (hy1 : y ≤ 1) :
    49 / 240 ≤ fiveExpected u x y fiveCompetitor -
      fiveExpected u x y fiveTruth := by
  rw [five_advantage]
  have hxpos : 0 ≤ x := by linarith
  have hxquad : x ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - x by linarith)
      (show 0 ≤ 1 + x by linarith)]
  have hinner : 0 ≤ 19 / 4 - x / 2 - x ^ 2 := by linarith
  have hfactor := mul_nonneg (show 0 ≤ x - 1 / 2 by linarith) hinner
  have hxpoly : 19 / 8 ≤ x * (5 - x ^ 2) := by nlinarith
  have hxpolynonneg : 0 ≤ x * (5 - x ^ 2) := by linarith
  have hscaled := mul_nonneg (show 0 ≤ y - 1 / 2 by linarith) hxpolynonneg
  have hxyshape : 19 / 16 ≤ y * (x * (5 - x ^ 2)) := by nlinarith
  have hxy : 1 / 4 ≤ x * y := by
    nlinarith [mul_nonneg (show 0 ≤ x - 1 / 2 by linarith)
      (show 0 ≤ y - 1 / 2 by linarith)]
  have hleft : 49 / 240 ≤ 8 * x * y / 3 := by nlinarith
  have hright : 49 / 240 ≤ (11 * x * y * (5 - x ^ 2) - 10) / 15 := by
    nlinarith
  have hmix := add_nonneg
    (mul_nonneg (show 0 ≤ 1 - u by linarith) (sub_nonneg.mpr hleft))
    (mul_nonneg hu0 (sub_nonneg.mpr hright))
  nlinarith

theorem five_gap_sharp_boundary :
    fiveExpected 1 (1 / 2) (1 / 2) fiveCompetitor -
      fiveExpected 1 (1 / 2) (1 / 2) fiveTruth = 49 / 240 := by
  rw [five_advantage]
  norm_num

/-- The statistical law-of-large-numbers application has this deterministic
core. Convergence is explicit, rather than asserted for an unspecified sampler. -/
theorem eventually_score_lt {a b : ℕ → ℝ} {A B : ℝ}
    (ha : Filter.Tendsto a Filter.atTop (nhds A))
    (hb : Filter.Tendsto b Filter.atTop (nhds B)) (hAB : A < B) :
    ∀ᶠ n in Filter.atTop, a n < b n := by
  have ha' : ∀ᶠ n in Filter.atTop, a n < (A + B) / 2 :=
    (tendsto_order.1 ha).2 _ (by linarith)
  have hb' : ∀ᶠ n in Filter.atTop, (A + B) / 2 < b n :=
    (tendsto_order.1 hb).1 _ (by linarith)
  filter_upwards [ha', hb'] with n hnA hnB
  exact hnA.trans hnB

theorem eventually_five_wrong_root (u x y : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 1 / 2 ≤ y) (hy1 : y ≤ 1)
    {truthScores rivalScores : ℕ → ℝ}
    (htruth : Filter.Tendsto truthScores Filter.atTop
      (nhds (fiveExpected u x y fiveTruth)))
    (hrival : Filter.Tendsto rivalScores Filter.atTop
      (nhds (fiveExpected u x y fiveCompetitor))) :
    ∀ᶠ n in Filter.atTop, truthScores n < rivalScores n := by
  apply eventually_score_lt htruth hrival
  have hgap := five_uniform_advantage u x y hu0 hu1 hx0 hx1 hy0 hy1
  linarith

end RootOptimization
