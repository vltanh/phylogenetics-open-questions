module

public import QuartetErrors.Main
public import QuartetErrors.Replicate
public import QuartetErrors.Family

@[expose] public section
namespace QuartetErrorsChallenge
open QuartetErrors
open ProbabilityTheory MeasureTheory

theorem reachable_iff {e : ℝ} {p q : Vec}
    (he : 0 ≤ e) (he1 : e ≤ 1) (hp : Prob p) (hq : Prob q) :
    Reachable e p q ↔ ∀ j, (1 - e) * p j ≤ q j := by
  exact QuartetErrors.reachable_iff he he1 hp hq

theorem interval_feasible_iff {e L U : ℝ} {q : Vec}
    (he : 0 ≤ e) (he1 : e ≤ 1) (hL : 0 ≤ L) (hLU : L ≤ U)
    (hU : U ≤ 1 / 2) (hq : Prob q) :
    IntervalFeasible e L U q ↔
      (1 - e) * L ≤ q 1 ∧ (1 - e) * L ≤ q 2 ∧
      |q 1 - q 2| ≤ e ∧ (1 - e) * (1 - 2 * U) ≤ q 0 := by
  exact QuartetErrors.interval_feasible_iff he he1 hL hLU hU hq

theorem tree_feasible_iff {e : ℝ} {q : Vec}
    (he : 0 ≤ e) (he1 : e ≤ 1) (hq : Prob q) :
    TreeFeasible e q ↔ max |q 1 - q 2| (1 - 3 * q 0) ≤ e := by
  exact QuartetErrors.tree_feasible_iff he he1 hq

theorem cut_feasible_iff {e : ℝ} {q : Vec}
    (he : 0 ≤ e) (he1 : e ≤ 1) (hq : Prob q) :
    CutFeasible e q ↔ |q 1 - q 2| ≤ e := by
  exact QuartetErrors.cut_feasible_iff he he1 hq

theorem any_tree_feasible_iff {e : ℝ} {q : Vec}
    (he : 0 ≤ e) (he1 : e ≤ 1) (hq : Prob q) :
    AnyTreeFeasible e q ↔ treeMargin q ≤ e := by
  exact QuartetErrors.any_tree_feasible_iff he he1 hq

theorem any_cut_feasible_iff {e : ℝ} {q : Vec}
    (he : 0 ≤ e) (he1 : e ≤ 1) (hq : Prob q) :
    AnyCutFeasible e q ↔ cutMargin q ≤ e := by
  exact QuartetErrors.any_cut_feasible_iff he he1 hq

theorem tree_margin_sorted {q : Vec} (hq : Prob q)
    (h01 : q 1 ≤ q 0) (h12 : q 2 ≤ q 1) :
    treeMargin q = q 1 - q 2 := by
  exact QuartetErrors.tree_margin_sorted hq h01 h12

theorem cut_margin_sorted {q : Vec}
    (h01 : q 1 ≤ q 0) (h12 : q 2 ≤ q 1) :
    cutMargin q = min (q 0 - q 1) (q 1 - q 2) := by
  exact QuartetErrors.cut_margin_sorted h01 h12

theorem tree_box_lower {eta : ℝ} {q z : Vec} (hq : Prob q) (hz : Prob z)
    (h01 : q 1 ≤ q 0) (h12 : q 2 ≤ q 1) (hb : Box eta q z) :
    max 0 (treeMargin q - 2 * eta) ≤ treeMargin z := by
  exact QuartetErrors.tree_box_lower hq hz h01 h12 hb

theorem tree_box_attainment {eta : ℝ} {q : Vec} (heta : 0 ≤ eta) (hq : Prob q)
    (h01 : q 1 ≤ q 0) (h12 : q 2 ≤ q 1) :
    ∃ z, Prob z ∧ Box eta q z ∧
      treeMargin z = max 0 (treeMargin q - 2 * eta) := by
  exact QuartetErrors.tree_box_attainment heta hq h01 h12

theorem cut_box_lower {eta : ℝ} {q z : Vec} (hb : Box eta q z) :
    max 0 (cutMargin q - 2 * eta) ≤ cutMargin z := by
  exact QuartetErrors.cut_box_lower hb

theorem cut_box_attainment {eta : ℝ} {q : Vec} (heta : 0 ≤ eta) (hq : Prob q)
    (h01 : q 1 ≤ q 0) (h12 : q 2 ≤ q 1) :
    ∃ z, Prob z ∧ Box eta q z ∧
      cutMargin z = max 0 (cutMargin q - 2 * eta) := by
  exact QuartetErrors.cut_box_attainment heta hq h01 h12

theorem positive_survives {e : ℝ} {p q : Vec}
    (he : 0 ≤ e) (he1 : e < 1) (hp : Prob p) (hq : Prob q)
    (hr : Reachable e p q) (j : Fin 3) (hpj : 0 < p j) : 0 < q j := by
  exact QuartetErrors.positive_survives he he1 hp hq hr j hpj

theorem positive_tree_attainer {q : Vec} (hq : Prob q)
    (h01 : q 1 ≤ q 0) (h12 : q 2 ≤ q 1)
    (hmin : 0 < q 2) (hspread : q 2 < q 0) :
    let e := q 1 - q 2
    let t := q 2 / (1 - e)
    0 < t ∧ t < 1 / 3 ∧ Reachable e (spoke t) q := by
  exact QuartetErrors.positive_tree_attainer hq h01 h12 hmin hspread

theorem four_cycle_inverse {q : Vec} (hq : Prob q)
    (hmin : 0 < q 2) (h20 : q 2 < q 0) (h21 : q 2 < q 1) :
    let g := (1 + q 1 - q 0) / 2
    let a := 3 * q 2 / (1 + q 0 - q 1)
    let b := 3 * q 2 / (1 + q 1 - q 0)
    0 < g ∧ g < 1 ∧ 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧
      fourCycle g a b = q := by
  exact QuartetErrors.four_cycle_inverse hq hmin h20 h21

theorem tree_cycle_ambiguity {q : Vec} (hq : Prob q)
    (h01 : q 1 < q 0) (h12 : q 2 < q 1) (hmin : 0 < q 2) :
    (∃ t, 0 < t ∧ t < 1 / 3 ∧ Reachable (q 1 - q 2) (spoke t) q) ∧
    (∃ g a b, 0 < g ∧ g < 1 ∧ 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧
      fourCycle g a b = q) ∧
    (∀ e : ℝ, 0 ≤ e → e ≤ 1 → e < q 1 - q 2 → ¬ AnyTreeFeasible e q) := by
  exact QuartetErrors.tree_cycle_ambiguity hq h01 h12 hmin

theorem cut_preserver_iff {M : Channel} (hM : Stochastic M) :
    CutPreserving M ↔ CutCollapse M ∨
      ∃ a s, -(1 / 2) ≤ a ∧ a ≤ 1 ∧ M = scaledPerm a s := by
  exact QuartetErrors.cut_preserver_iff hM

theorem tree_preserver_iff {M : Channel} (hM : Stochastic M) :
    TreePreserving M ↔ TreeCollapse M ∨
      ∃ a s, 0 ≤ a ∧ a ≤ 1 ∧ M = scaledPerm a s := by
  exact QuartetErrors.tree_preserver_iff hM

theorem cut_preserver_probes_iff {M : Channel} (hM : Stochastic M) :
    CutPreserving M ↔ ProbePasses CutPoint M := by
  exact QuartetErrors.cut_preserver_probes_iff hM

theorem tree_preserver_probes_iff {M : Channel} (hM : Stochastic M) :
    TreePreserving M ↔ ProbePasses TreePoint M := by
  exact QuartetErrors.tree_preserver_probes_iff hM

theorem tree_preserver_small_error_iff {M : Channel} {e : ℝ}
    (hM : Stochastic M) (he : 0 ≤ e) (he2 : e < 2 / 3) (hb : ErrorBound e M) :
    TreePreserving M ↔ ∃ a, 1 - 3 * e / 2 ≤ a ∧ a ≤ 1 ∧ M = scaledPerm a 0 := by
  exact QuartetErrors.tree_preserver_small_error_iff hM he he2 hb

theorem cut_preserver_small_error_iff {M : Channel} {e : ℝ}
    (hM : Stochastic M) (he : 0 ≤ e) (he2 : e < 1 / 2) (hb : ErrorBound e M) :
    CutPreserving M ↔ ∃ a, 1 - 3 * e / 2 ≤ a ∧ a ≤ 1 ∧ M = scaledPerm a 0 := by
  exact QuartetErrors.cut_preserver_small_error_iff hM he he2 hb

theorem tree_preserver_cutoff_sharp :
    Stochastic treeCutoffChannel ∧ ErrorBound (2 / 3) treeCutoffChannel ∧
    TreePreserving treeCutoffChannel ∧ ¬ ∃ a, treeCutoffChannel = scaledPerm a 0 := by
  exact QuartetErrors.tree_preserver_cutoff_sharp

theorem cut_preserver_cutoff_sharp :
    Stochastic (scaledPerm (-(1 / 2)) 3) ∧ ErrorBound (1 / 2) (scaledPerm (-(1 / 2)) 3) ∧
    CutPreserving (scaledPerm (-(1 / 2)) 3) ∧
    ¬ ∃ a, scaledPerm (-(1 / 2)) 3 = scaledPerm a 0 := by
  exact QuartetErrors.cut_preserver_cutoff_sharp

theorem directional_calibration {n : ℕ} (v : Panels n) (hv : v.Valid) (i : Fin 3) :
    v.p i = v.q i + v.misses i - v.spurious i ∧
    0 ≤ v.misses i ∧ 0 ≤ v.spurious i ∧
    3 * v.misses i ≤ 2 * v.p i ∧
    2 * v.misses i + 3 * v.spurious i ≤ 6 * v.d i := by
  exact QuartetErrors.directional_calibration v hv i

theorem calibrated_caps {n : ℕ} (v : Panels n) (hv : v.Valid) (i : Fin 3)
    {L U : ℝ} (hl : L ≤ v.q i) (hu : v.d i ≤ U) :
    L - 2 * U ≤ v.p i ∧ v.p i ≤ v.q i + 3 * U ∧
    (2 * U ≤ L → (L + 3 * U) * v.misses i ≤ 3 * U * v.p i) := by
  exact QuartetErrors.calibrated_caps v hv i hl hu

theorem total_calibration {n : ℕ} (v : Panels n) (hv : v.Valid) :
    v.err ≤ total v.d ∧ total v.d ≤ 2 * v.err := by
  exact QuartetErrors.total_calibration v hv

theorem max_disagreement {n : ℕ} (v : Panels n) (hv : v.Valid) :
    total v.d ≤ 2 / 3 := by
  exact QuartetErrors.max_disagreement v hv

theorem box_intersection (l u : Vec) (b : ℝ) :
    boxFits l u b ↔ ∃ s, 0 ≤ s ∧ s ≤ b ∧ ∀ i, l i ≤ spoke s i ∧ spoke s i ≤ u i := by
  exact QuartetErrors.box_intersection l u b

theorem calibrated_screen {n : ℕ} (v : Panels n) (hv : v.Valid)
    (qhat dhat : Vec) (r : ℝ)
    (hl : ∀ i, qhat i - 2 * dhat i - 3 * r / 2 ≤ v.q i - 2 * v.d i)
    (hu : ∀ i, v.q i + 3 * v.d i ≤ qhat i + 3 * dhat i + 2 * r)
    {s b : ℝ} (hs : 0 ≤ s) (hb : s ≤ b) (hp : v.p = spoke s) :
    boxFits (fun i => qhat i - 2 * dhat i - 3 * r / 2)
      (fun i => qhat i + 3 * dhat i + 2 * r) b := by
  exact QuartetErrors.calibrated_screen v hv qhat dhat r hl hu hs hb hp

theorem calibrated_star {n : ℕ} (v : Panels n) (hv : v.Valid)
    (qhat dhat : Vec) (r : ℝ)
    (hl : ∀ i, qhat i - 2 * dhat i - 3 * r / 2 ≤ v.q i - 2 * v.d i)
    (hu : ∀ i, v.q i + 3 * v.d i ≤ qhat i + 3 * dhat i + 2 * r)
    (hp : v.p = uniform) (i : Fin 3) :
    qhat i - 2 * dhat i - 3 * r / 2 ≤ 1 / 3 ∧
    1 / 3 ≤ qhat i + 3 * dhat i + 2 * r := by
  exact QuartetErrors.calibrated_star v hv qhat dhat r hl hu hp i

theorem simultaneous_bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m n : ℕ} (hn : 0 < n) (X : Fin m → Fin n → Ω → ℝ)
    (hX : ∀ j, iIndepFun (X j) μ)
    (hm : ∀ j k, AEMeasurable (X j k) μ)
    (hb : ∀ j k ω, X j k ω ∈ Set.Icc (0 : ℝ) 1)
    {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | ∃ j, (n : ℝ) * r ≤ ∑ k, (X j k ω - ∫ y, X j k y ∂μ)} ≤
      m * Real.exp (-2 * n * r ^ 2) := by
  exact QuartetErrors.simultaneous_bound μ hn X hX hm hb hr

theorem rational_radius {n k m : ℕ} {r δ : ℝ} (hr : (k : ℝ) ≤ 2 * n * r ^ 2)
    (hd : (m : ℝ) ≤ δ * 2 ^ k) :
    (m : ℝ) * Real.exp (-2 * n * r ^ 2) ≤ δ := by
  exact QuartetErrors.rational_radius hr hd

theorem indistinguishable_panels :
    panelA.Valid ∧ panelB.Valid ∧ panelA.Strict ∧ panelB.Strict ∧
    panelA.joint = panelB.joint ∧ panelA.err = 1 / 8 ∧ panelB.err = 21 / 164 ∧
    panelA.p = ![1 / 4, 1 / 4, 1 / 2] ∧ panelB.p = ![8 / 41, 25 / 82, 1 / 2] ∧
    TreePoint panelA.p ∧ ¬ CutPoint panelB.p := by
  exact QuartetErrors.indistinguishable_panels

end QuartetErrorsChallenge
