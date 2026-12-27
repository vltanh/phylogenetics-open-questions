import QuartetErrors.Defs

/-! Statement-only targets. Deliberate placeholders; not the proof development. -/
namespace QuartetErrorsChallenge
open QuartetErrors

/-- Lemma 1. -/
theorem reachable_iff {e : ℝ} {p q : Vec}
    (he : 0 ≤ e) (he1 : e ≤ 1) (hp : Prob p) (hq : Prob q) :
    Reachable e p q ↔ ∀ j, (1 - e) * p j ≤ q j := by
  sorry

/-- Theorem 2. -/
theorem interval_feasible_iff {e L U : ℝ} {q : Vec}
    (he : 0 ≤ e) (he1 : e ≤ 1) (hL : 0 ≤ L) (hLU : L ≤ U)
    (hU : U ≤ 1 / 2) (hq : Prob q) :
    IntervalFeasible e L U q ↔
      (1 - e) * L ≤ q 1 ∧ (1 - e) * L ≤ q 2 ∧
      |q 1 - q 2| ≤ e ∧ (1 - e) * (1 - 2 * U) ≤ q 0 := by
  sorry

/-- Corollary 3: tree. -/
theorem tree_feasible_iff {e : ℝ} {q : Vec}
    (he : 0 ≤ e) (he1 : e ≤ 1) (hq : Prob q) :
    TreeFeasible e q ↔ max |q 1 - q 2| (1 - 3 * q 0) ≤ e := by
  sorry

/-- Corollary 3: cut. -/
theorem cut_feasible_iff {e : ℝ} {q : Vec}
    (he : 0 ≤ e) (he1 : e ≤ 1) (hq : Prob q) :
    CutFeasible e q ↔ |q 1 - q 2| ≤ e := by
  sorry

/-- Theorem 4: all tree topologies. -/
theorem any_tree_feasible_iff {e : ℝ} {q : Vec}
    (he : 0 ≤ e) (he1 : e ≤ 1) (hq : Prob q) :
    AnyTreeFeasible e q ↔ treeMargin q ≤ e := by
  sorry

/-- Theorem 4: all cut lines. -/
theorem any_cut_feasible_iff {e : ℝ} {q : Vec}
    (he : 0 ≤ e) (he1 : e ≤ 1) (hq : Prob q) :
    AnyCutFeasible e q ↔ cutMargin q ≤ e := by
  sorry

/-- Theorem 4: sorted tree margin. -/
theorem tree_margin_sorted {q : Vec} (hq : Prob q)
    (h01 : q 1 ≤ q 0) (h12 : q 2 ≤ q 1) :
    treeMargin q = q 1 - q 2 := by
  sorry

/-- Theorem 4: sorted cut margin. -/
theorem cut_margin_sorted {q : Vec}
    (h01 : q 1 ≤ q 0) (h12 : q 2 ≤ q 1) :
    cutMargin q = min (q 0 - q 1) (q 1 - q 2) := by
  sorry

/-- Theorem 5: tree lower bound. -/
theorem tree_box_lower {eta : ℝ} {q z : Vec} (hq : Prob q) (hz : Prob z)
    (h01 : q 1 ≤ q 0) (h12 : q 2 ≤ q 1) (hb : Box eta q z) :
    max 0 (treeMargin q - 2 * eta) ≤ treeMargin z := by
  sorry

/-- Theorem 5: tree attainment. -/
theorem tree_box_attainment {eta : ℝ} {q : Vec} (heta : 0 ≤ eta) (hq : Prob q)
    (h01 : q 1 ≤ q 0) (h12 : q 2 ≤ q 1) :
    ∃ z, Prob z ∧ Box eta q z ∧
      treeMargin z = max 0 (treeMargin q - 2 * eta) := by
  sorry

/-- Theorem 5: cut lower bound. -/
theorem cut_box_lower {eta : ℝ} {q z : Vec} (hb : Box eta q z) :
    max 0 (cutMargin q - 2 * eta) ≤ cutMargin z := by
  sorry

/-- Theorem 5: cut attainment. -/
theorem cut_box_attainment {eta : ℝ} {q : Vec} (heta : 0 ≤ eta) (hq : Prob q)
    (h01 : q 1 ≤ q 0) (h12 : q 2 ≤ q 1) :
    ∃ z, Prob z ∧ Box eta q z ∧
      cutMargin z = max 0 (cutMargin q - 2 * eta) := by
  sorry

/-- Proposition 6: zero-coordinate obstruction. -/
theorem positive_survives {e : ℝ} {p q : Vec}
    (he : 0 ≤ e) (he1 : e < 1) (hp : Prob p) (hq : Prob q)
    (hr : Reachable e p q) (j : Fin 3) (hpj : 0 < p j) : 0 < q j := by
  sorry

/-- Proposition 6: positive tree witness. -/
theorem positive_tree_attainer {q : Vec} (hq : Prob q)
    (h01 : q 1 ≤ q 0) (h12 : q 2 ≤ q 1)
    (hmin : 0 < q 2) (hspread : q 2 < q 0) :
    let e := q 1 - q 2
    let t := q 2 / (1 - e)
    0 < t ∧ t < 1 / 3 ∧ Reachable e (spoke t) q := by
  sorry

/-- Theorem 7. -/
theorem four_cycle_inverse {q : Vec} (hq : Prob q)
    (hmin : 0 < q 2) (h20 : q 2 < q 0) (h21 : q 2 < q 1) :
    let g := (1 + q 1 - q 0) / 2
    let a := 3 * q 2 / (1 + q 0 - q 1)
    let b := 3 * q 2 / (1 + q 1 - q 0)
    0 < g ∧ g < 1 ∧ 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧
      fourCycle g a b = q := by
  sorry

/-- Corollary 8. -/
theorem tree_cycle_ambiguity {q : Vec} (hq : Prob q)
    (h01 : q 1 < q 0) (h12 : q 2 < q 1) (hmin : 0 < q 2) :
    (∃ t, 0 < t ∧ t < 1 / 3 ∧ Reachable (q 1 - q 2) (spoke t) q) ∧
    (∃ g a b, 0 < g ∧ g < 1 ∧ 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧
      fourCycle g a b = q) ∧
    (∀ e : ℝ, 0 ≤ e → e ≤ 1 → e < q 1 - q 2 → ¬ AnyTreeFeasible e q) := by
  sorry

/-- Theorem 9a: all cut preservers. -/
theorem cut_preserver_iff {M : Channel} (hM : Stochastic M) :
    CutPreserving M ↔ CutCollapse M ∨
      ∃ a s, -(1 / 2) ≤ a ∧ a ≤ 1 ∧ M = scaledPerm a s := by
  sorry

/-- Theorem 9b: all tree preservers. -/
theorem tree_preserver_iff {M : Channel} (hM : Stochastic M) :
    TreePreserving M ↔ TreeCollapse M ∨
      ∃ a s, 0 ≤ a ∧ a ≤ 1 ∧ M = scaledPerm a s := by
  sorry

/-- Theorem 10a: cut probes. -/
theorem cut_preserver_probes_iff {M : Channel} (hM : Stochastic M) :
    CutPreserving M ↔ ProbePasses CutPoint M := by
  sorry

/-- Theorem 10b: tree probes. -/
theorem tree_preserver_probes_iff {M : Channel} (hM : Stochastic M) :
    TreePreserving M ↔ ProbePasses TreePoint M := by
  sorry

/-- Corollary 11a: tree safety. -/
theorem tree_preserver_small_error_iff {M : Channel} {e : ℝ}
    (hM : Stochastic M) (he : 0 ≤ e) (he2 : e < 2 / 3) (hb : ErrorBound e M) :
    TreePreserving M ↔ ∃ a, 1 - 3 * e / 2 ≤ a ∧ a ≤ 1 ∧ M = scaledPerm a 0 := by
  sorry

/-- Corollary 11b: cut safety. -/
theorem cut_preserver_small_error_iff {M : Channel} {e : ℝ}
    (hM : Stochastic M) (he : 0 ≤ e) (he2 : e < 1 / 2) (hb : ErrorBound e M) :
    CutPreserving M ↔ ∃ a, 1 - 3 * e / 2 ≤ a ∧ a ≤ 1 ∧ M = scaledPerm a 0 := by
  sorry

/-- Proposition 12a: tree cutoff. -/
theorem tree_preserver_cutoff_sharp :
    Stochastic treeCutoffChannel ∧ ErrorBound (2 / 3) treeCutoffChannel ∧
    TreePreserving treeCutoffChannel ∧ ¬ ∃ a, treeCutoffChannel = scaledPerm a 0 := by
  sorry

/-- Proposition 12b: cut cutoff. -/
theorem cut_preserver_cutoff_sharp :
    Stochastic (scaledPerm (-(1 / 2)) 3) ∧ ErrorBound (1 / 2) (scaledPerm (-(1 / 2)) 3) ∧
    CutPreserving (scaledPerm (-(1 / 2)) 3) ∧
    ¬ ∃ a, scaledPerm (-(1 / 2)) 3 = scaledPerm a 0 := by
  sorry

end QuartetErrorsChallenge
