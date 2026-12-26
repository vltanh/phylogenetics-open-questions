module

public import PamPosteriorTrees.Main

public section

open scoped BigOperators
open PamPosteriorTrees

namespace PamPosteriorTreesChallenge

theorem joint_risk {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] (val : K → ℝ)
    (q : (I → K) → ℝ) (p : I → K → ℝ) (α d : I → ℝ)
    (_hq : MassLaw q) (hMarginal : coordinateMarginal q = p) :
    (∑ x, q x * ∑ i, α i * |d i - val (x i)|) = absoluteRisk val p α d := by
  exact PamPosteriorTrees.joint_risk val q p α d _hq hMarginal

theorem risk_epigraph {K : Type*} [Fintype K] (val p : K → ℝ) (hp : MassLaw p) (d : ℝ) :
    (∀ c, riskLine val p c d ≤ ∑ x, p x * |d - val x|) ∧
      ∃ c, riskLine val p c d = ∑ x, p x * |d - val x| := by
  exact PamPosteriorTrees.risk_epigraph val p hp d

theorem optimal_lengths {I E K : Type*} [Fintype I] [Fintype E] [Fintype K]
    (val : K → ℝ) (p : I → K → ℝ) (α : I → ℝ) (M : ℝ)
    (path : I → Finset E) (hp : ∀ i, MassLaw (p i))
    (hα : ∀ i, 0 < α i) (hM : 0 ≤ M) (hval : ∀ x, val x ≤ M) :
    (∀ w : E → ℝ, (∀ e, 0 ≤ w e) →
      absoluteRisk val p α (treePaths path (fun e => min (w e) M)) ≤
      absoluteRisk val p α (treePaths path w)) ∧
    ∃ w : E → ℝ, (∀ e, w e ∈ Set.Icc 0 M) ∧
      ∀ u : E → ℝ, (∀ e, 0 ≤ u e) →
        absoluteRisk val p α (treePaths path w) ≤ absoluteRisk val p α (treePaths path u) := by
  exact PamPosteriorTrees.optimal_lengths val p α M path hp hα hM hval

theorem four_point_quartet (d : QState ℝ) (_hnonnegative : ∀ j b, 0 ≤ d j b) :
    Additive d ↔ hasTriangles d ∧ fourPoint (blockSums id d) := by
  exact PamPosteriorTrees.four_point_quartet d _hnonnegative

theorem sharp_split_interval {K : Type*} [Fintype K] (val : K → ℝ)
    (p : QState (K → ℝ)) (s : Option (Fin 3))
    (hfeasible : ∃ q, Coherent val p q) :
    ∃ lo hi, Coherent val p lo ∧ Coherent val p hi ∧
      ∀ q, Coherent val p q →
        splitMass val lo s ≤ splitMass val q s ∧ splitMass val q s ≤ splitMass val hi s := by
  exact PamPosteriorTrees.sharp_split_interval val p s hfeasible

theorem sum_law_lift {K : Type*} [Fintype K] (val : K → ℝ) (p : QState (K → ℝ))
    (Y : (Fin 3 → ℝ) → ℝ) (_hp : ∀ i b, MassLaw (p i b)) :
    (∃ X, Reduced val p X Y) ↔
      ∃ q, Joint p q ∧ (∀ x, 0 < q x → fourPoint (blockSums val x)) ∧
        sumPush val q = Y ∧ ∀ s, splitMass val q s = splitFromSums val Y s := by
  exact PamPosteriorTrees.sum_law_lift val p Y _hp

theorem coherent_sum_law_lift {K : Type*} [Fintype K] (val : K → ℝ) (p : QState (K → ℝ))
    (Y : (Fin 3 → ℝ) → ℝ) (hp : ∀ i b, MassLaw (p i b))
    (hval : ∀ x, 0 ≤ val x) (htri : UniversalTriangles val p) :
    (∃ X, Reduced val p X Y) ↔
      ∃ q, Coherent val p q ∧ sumPush val q = Y ∧
        ∀ s, splitMass val q s = splitFromSums val Y s := by
  exact PamPosteriorTrees.coherent_sum_law_lift val p Y hp hval htri

theorem mean_star_example :
    (∀ i, (∑ x, meanDemoMarginal i x * meanDemoVal x) = 108/5) ∧
    let d := fun pair : Fin 3 × Bool => meanDemoVal (meanDemoAtom 1 pair.1)
    let p := fun pair : Fin 3 × Bool => meanDemoMarginal pair.1
    (∀ pair, d pair = if pair.1 = 1 then 20 else 21) ∧
    ∀ y : (Fin 3 × Bool) → ℝ, y ≠ d →
      absoluteRisk meanDemoVal p (fun _ => 1) d <
      absoluteRisk meanDemoVal p (fun _ => 1) y := by
  exact PamPosteriorTrees.mean_star_example

theorem demo_split_reversal :
    Coherent demoVal demoMarginals firstDemo ∧ Coherent demoVal demoMarginals secondDemo ∧
    splitMass demoVal firstDemo (some 0) = 1/4 ∧ splitMass demoVal firstDemo (some 1) = 1/2 ∧
    splitMass demoVal secondDemo (some 0) = 1/2 ∧ splitMass demoVal secondDemo (some 1) = 1/4 ∧
    splitMass demoVal firstDemo none = 1/4 ∧ splitMass demoVal secondDemo none = 1/4 := by
  exact PamPosteriorTrees.demo_split_reversal

end PamPosteriorTreesChallenge
