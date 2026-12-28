module

public import QuartetErrors.Channel

@[expose] public section

namespace QuartetErrors

/-- Paper Theorem 2: the complete image of a truncated equality spoke under bounded error. -/
theorem interval_feasible_iff {e L U : ℝ} {q : Vec}
    (he : 0 ≤ e) (he1 : e ≤ 1) (hL : 0 ≤ L) (hLU : L ≤ U)
    (hU : U ≤ 1 / 2) (hq : Prob q) :
    IntervalFeasible e L U q ↔
      (1 - e) * L ≤ q 1 ∧ (1 - e) * L ≤ q 2 ∧
      |q 1 - q 2| ≤ e ∧ (1 - e) * (1 - 2 * U) ≤ q 0 := by
  have hk : 0 ≤ 1 - e := by linarith
  constructor
  · rintro ⟨t, htL, htU, hreach⟩
    have ht0 : 0 ≤ t := le_trans hL htL
    have ht2 : t ≤ 1 / 2 := le_trans htU hU
    have hd := (reachable_iff he he1 (spoke_prob ht0 ht2) hq).mp hreach
    have h0 := hd 0
    have h1 := hd 1
    have h2 := hd 2
    simp [spoke] at h0 h1 h2
    have hs := hq.2
    unfold total at hs
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith [mul_nonneg hk (sub_nonneg.mpr htL)]
    · nlinarith [mul_nonneg hk (sub_nonneg.mpr htL)]
    · rw [abs_le]
      constructor <;> nlinarith
    · nlinarith [mul_nonneg hk (sub_nonneg.mpr htU)]
  · rintro ⟨h1, h2, hgap, h0⟩
    by_cases hz : e = 1
    · refine ⟨L, le_rfl, hLU, ?_⟩
      apply (reachable_iff he he1 (spoke_prob hL (le_trans hLU hU)) hq).mpr
      intro j
      simpa [hz] using hq.1 j
    · have hkp : 0 < 1 - e := sub_pos.mpr (lt_of_le_of_ne he1 hz)
      let w := min (q 1) (min (q 2) ((1 - e) * U))
      have hw1 : w ≤ q 1 := min_le_left _ _
      have hw2 : w ≤ q 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hwU : w ≤ (1 - e) * U :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have hwL : (1 - e) * L ≤ w := by
        apply le_min h1
        apply le_min h2
        exact mul_le_mul_of_nonneg_left hLU hk
      have hw0 : 0 ≤ w := le_trans (mul_nonneg hk hL) hwL
      have hs := hq.2
      unfold total at hs
      have hgap' := abs_le.mp hgap
      have hwmajor : (1 - e - q 0) / 2 ≤ w := by
        apply le_min
        · linarith [hgap'.2]
        apply le_min
        · linarith [hgap'.1]
        · nlinarith
      let t := w / (1 - e)
      have hwt : (1 - e) * t = w := by
        dsimp [t]
        field_simp [ne_of_gt hkp]
      have htL : L ≤ t := by nlinarith
      have htU : t ≤ U := by nlinarith
      refine ⟨t, htL, htU, ?_⟩
      apply (reachable_iff he he1
        (spoke_prob (le_trans hL htL) (le_trans htU hU)) hq).mpr
      intro j
      fin_cases j <;> simp [spoke] <;> nlinarith

/-- Paper Corollary 3a, with the major topology in coordinate zero. -/
theorem tree_feasible_iff {e : ℝ} {q : Vec}
    (he : 0 ≤ e) (he1 : e ≤ 1) (hq : Prob q) :
    TreeFeasible e q ↔ max |q 1 - q 2| (1 - 3 * q 0) ≤ e := by
  rw [TreeFeasible, interval_feasible_iff he he1 (by norm_num) (by norm_num)
    (by norm_num) hq]
  have hq1 := hq.1 1
  have hq2 := hq.1 2
  rw [max_le_iff]
  constructor
  · rintro ⟨_, _, hg, h0⟩
    exact ⟨hg, by nlinarith⟩
  · rintro ⟨hg, h0⟩
    refine ⟨by nlinarith, by nlinarith, hg, ?_⟩
    nlinarith

/-- Paper Corollary 3b: either side of the equality line is allowed. -/
theorem cut_feasible_iff {e : ℝ} {q : Vec}
    (he : 0 ≤ e) (he1 : e ≤ 1) (hq : Prob q) :
    CutFeasible e q ↔ |q 1 - q 2| ≤ e := by
  rw [CutFeasible, interval_feasible_iff he he1 (by norm_num) (by norm_num)
    (by norm_num) hq]
  have hq0 := hq.1 0
  have hq1 := hq.1 1
  have hq2 := hq.1 2
  constructor
  · exact fun h => h.2.2.1
  · intro h
    exact ⟨by nlinarith, by nlinarith, h, by nlinarith⟩

/-- Paper Theorem 4a, all three choices of the true tree topology. -/
theorem any_tree_feasible_iff {e : ℝ} {q : Vec}
    (he : 0 ≤ e) (he1 : e ≤ 1) (hq : Prob q) :
    AnyTreeFeasible e q ↔ treeMargin q ≤ e := by
  unfold AnyTreeFeasible treeMargin
  rw [tree_feasible_iff he he1 hq,
    tree_feasible_iff he he1 (rotate_prob hq),
    tree_feasible_iff he he1 (rotate_prob (rotate_prob hq))]
  simp [rotate, min_le_iff]

/-- Paper Theorem 4b, the complete cut-CF union. -/
theorem any_cut_feasible_iff {e : ℝ} {q : Vec}
    (he : 0 ≤ e) (he1 : e ≤ 1) (hq : Prob q) :
    AnyCutFeasible e q ↔ cutMargin q ≤ e := by
  unfold AnyCutFeasible cutMargin
  rw [cut_feasible_iff he he1 hq,
    cut_feasible_iff he he1 (rotate_prob hq),
    cut_feasible_iff he he1 (rotate_prob (rotate_prob hq))]
  simp [rotate, min_le_iff]

end QuartetErrors
